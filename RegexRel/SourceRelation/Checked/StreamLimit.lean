module

public import RegexRel.SourceMatch.EmitTrace

/-! An initially empty file accepts at most k bytes. Under the write-all
contract a short positive write is retried. The next attempt with no
capacity fails. Logical frames may share one file or be split into chunks. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.StreamLimit
open SourceMatch Emit

def send (room : Nat) (b : ByteArray) : Receipt :=
  if b.size ≤ room then .delivered else .abort .otherWrite room

theorem delivered (room : Nat) (b : ByteArray) :
    send room b = .delivered ↔ b.size ≤ room := by
  simp [send]

theorem failed {room n : Nat} {b : ByteArray} {why : Fault} :
    send room b = .abort why n ↔ room < b.size ∧ why = .otherWrite ∧ n = room := by
  unfold send
  split <;> simp_all [eq_comm]

theorem whole {b : ByteArray} {n : Nat} (le : b.size ≤ n) : b.extract 0 n = b := by
  have h := congrArg (fun a : ByteArray => a.extract 0 n) (ByteArray.extract_zero_size (b := b))
  simp only [ByteArray.extract_extract,Nat.zero_add,min_eq_right le] at h
  exact h.symm.trans ByteArray.extract_zero_size

theorem sent (room : Nat) (b : ByteArray) :
    (send room b).bytes b = b.extract 0 room := by
  unfold send
  split
  · exact (whole ‹_›).symm
  · rfl

def flatten : List ByteArray → ByteArray
  | [] => .empty
  | b :: bs => b ++ flatten bs

structure Observation where
  bytes : ByteArray
  failedAt : Option Nat
  deriving DecidableEq

def writeAll : Nat → List ByteArray → Observation
  | _, [] => ⟨.empty,none⟩
  | k, b :: bs =>
    if b.size ≤ k then
      let next := writeAll (k - b.size) bs
      ⟨b ++ next.bytes, next.failedAt.map Nat.succ⟩
    else ⟨b.extract 0 k,some 0⟩

theorem visible (k : Nat) (bs : List ByteArray) :
    (writeAll k bs).bytes = (flatten bs).extract 0 k := by
  induction bs generalizing k with
  | nil => exact (whole (b := ByteArray.empty) (n := k) (Nat.zero_le _)).symm
  | cons b bs ih =>
    rw [flatten,ByteArray.extract_append]
    simp only [writeAll,Nat.zero_sub]
    split
    · rename_i h
      rw [whole h]
      exact congrArg (fun t => b ++ t) (ih (k-b.size))
    · rename_i h
      have z : k - b.size = 0 := by omega
      simp [z]

theorem succeeds (k : Nat) (bs : List ByteArray) :
    (writeAll k bs).failedAt = none ↔ (flatten bs).size ≤ k := by
  induction bs generalizing k with
  | nil => simp [writeAll,flatten]
  | cons b bs ih =>
    simp only [writeAll,flatten,ByteArray.size_append]
    split
    · simp only [Option.map_eq_none_iff,ih]
      omega
    · simp only [Option.some_ne_none, false_iff]
      omega

theorem first (k i : Nat) (bs : List ByteArray) :
    (writeAll k bs).failedAt = some i ↔
      ∃ before b after, bs = before ++ b :: after ∧ before.length = i ∧
        (flatten before).size ≤ k ∧ k < (flatten before).size + b.size := by
  induction bs generalizing k i with
  | nil =>
    constructor
    · simp [writeAll]
    · rintro ⟨pre,b,post,eq,_⟩
      simp at eq
  | cons b bs ih =>
    constructor
    · intro h
      rw [writeAll] at h
      split at h
      · rename_i fit
        obtain ⟨j,fault,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨pre,c,post,e,rfl,paid,exceeds⟩ := (ih _ _).mp fault
        refine ⟨b :: pre,c,post,by rw [e]; rfl,rfl,?_⟩
        simp only [flatten,ByteArray.size_append]
        omega
      · obtain rfl := Option.some.inj h
        exact ⟨[],b,bs,rfl,rfl,by simp [flatten]; omega⟩
    · rintro ⟨pre,c,post,e,rfl,paid,exceeds⟩
      cases pre with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        simp [flatten] at exceeds
        simp [writeAll,Nat.not_le.mpr exceeds]
      | cons d pre =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        simp only [flatten,ByteArray.size_append] at paid exceeds
        rw [writeAll, ite_eq_left (by omega : b.size ≤ k)]
        have fault := (ih (k-b.size) pre.length).mpr ⟨pre,c,post,rfl,rfl,by omega⟩
        simp
        exact fault

/-- Invert an aborted write without a supplied count. -/
def cut (b part : ByteArray) : Bool :=
  decide (part.size < b.size) && (b.extract 0 part.size == part)

theorem cut_iff (b part : ByteArray) :
    cut b part = true ↔ part.size < b.size ∧ b.extract 0 part.size = part := by
  simp [cut]

theorem infer (bs : List ByteArray) (part : ByteArray) (k : Nat) :
    ((writeAll k bs).bytes = part ∧ (writeAll k bs).failedAt ≠ none) ↔
      cut (flatten bs) part = true ∧ k = part.size := by
  simp only [visible,ne_eq,succeeds,cut_iff]
  constructor
  · rintro ⟨h,short⟩
    have eq := congrArg ByteArray.size h
    simp only [ByteArray.size_extract] at eq
    have same : k = part.size := by omega
    rw [← same]
    exact ⟨⟨by omega,h⟩,rfl⟩
  · rintro ⟨⟨h,e⟩,rfl⟩
    exact ⟨e,by omega⟩

theorem rechunk {xs ys : List ByteArray} (e : flatten xs = flatten ys) (k : Nat) :
    (writeAll k xs).bytes = (writeAll k ys).bytes ∧
    ((writeAll k xs).failedAt = none ↔ (writeAll k ys).failedAt = none) := by
  rw [visible,visible,succeeds,succeeds,e]
  simp

/-- The boundary byte after a complete header belongs to the report. -/
theorem two_frames (h b : ByteArray) (k : Nat) :
    (writeAll k [h,b]).failedAt =
      if k < h.size then some 0 else if k < h.size + b.size then some 1 else none := by
  by_cases firstCut : k < h.size
  · simp [writeAll,firstCut,Nat.not_le.mpr firstCut]
  · by_cases secondCut : k < h.size + b.size
    · simp [writeAll,firstCut,secondCut,show h.size ≤ k by omega,show ¬b.size ≤ k-h.size by omega]
    · simp [writeAll,firstCut,secondCut,show h.size ≤ k by omega,show b.size ≤ k-h.size by omega]

def service (k width : Nat) : Service
  | .header, frame => send k frame
  | .diagnostic, _ => .delivered
  | _, frame => send (k-width) frame

theorem body_bytes (json : Bool) (header frame : ByteArray) (k : Nat)
    (ok : header.size ≤ k) :
    header ++ (service k header.size (Emit.body json) frame).bytes frame =
      (header ++ frame).extract 0 k := by
  cases json <;> simp [Emit.body,service,sent,ByteArray.extract_append,whole ok]

theorem report_abort (json : Bool) (header frame : ByteArray) (k : Nat)
    (ok : header.size ≤ k) :
    (service k header.size (Emit.body json) frame).fault = some .otherWrite ↔
      k < (header ++ frame).size := by
  have he : service k header.size (Emit.body json) frame = send (k-header.size) frame := by
    cases json <;> rfl
  rw [he,ByteArray.size_append]
  unfold send
  split <;> simp [Receipt.fault] <;> omega

end RegexRel.SourceRelation.Checked.StreamLimit
