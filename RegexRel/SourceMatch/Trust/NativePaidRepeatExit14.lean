module

public import RegexRel.SourceMatch.Trust.NativePaidRepeat14

/-! The first underfunded allocation is determined by the actual
configuration and the incoming physical balance. In every refused run,
the paid prefix and unspent balance exactly partition the initial funds. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativePaidRepeatExit14

open NativePaidRepeat14
open NativePaidDotRoute14 (bumpedCall beforeGrowth price)
open NativeParserStore14 (Physical Arena dot_ready)
open NativeParserFrame14 (classRoom VacantAbove)
open NativeClassScan14 (InputCell)
open NativeAtomDot14 (frontier)
open NativePlacementPay14 (domainCost)
open NativeDotDomain14 (capacity)
open MirBorrow14 (Ref read)
open MirCursor14 (Cursor)
open MirCursorModel14 (Related)
open RustParserStream (Entry peek)
open RegexSourceLanguage (Policy)

def denialLine (p : Policy) (funds : Nat) :=
  if funds < 8 * capacity p.alphabet then 29900
  else if funds < domainCost p.alphabet then 29609
  else if funds < domainCost p.alphabet + 8 then 29446
  else 30623

variable (im : Image raw manifest) {b cap : Nat} {a : Arena} {s : Physical} {r : Ref}
  {cell : InputCell} {cursor : Cursor Policy} {funds : Nat}

theorem denied (room : classRoom b cap) (fresh : VacantAbove b cap s)
    (valid : a.Valid) (live : read cell r = some cursor) (exclusive : r.loan.kind = .exclusive)
    (related : Related cursor) (width : cursor.input.utf8ByteSize < 2^64)
    {e : Entry} (found : peek cursor.input cursor.pos = some e) (isDot : e.character = '.')
    (short : funds < price cursor.config.alphabet cursor.config.dotMatchesNewline)
    (space : frontier a.limit cursor.config.alphabet cursor.config.dotMatchesNewline < 2^63) :
    Short im b cap a s r cell funds cursor (denialLine cursor.config funds) := by
  have routed := (NativePaidDotRoute14.receiver (im := image im) live exclusive related width found isDot).1
  have correct := dot_ready s r room valid
  have bound := domain_room space
  unfold denialLine
  split
  · rename_i low
    have ran := NativePaidDotRoute14.copy_denied
      (c := NativeParserStore14.dot a b cap (NativeParserStack14.atomIn b s r)) routed low
    exact short_of im room fresh ran rfl low (by simp)
  rename_i enoughCopy
  split
  · rename_i low
    obtain ⟨scratch,source,_,_,ran⟩ :=
      NativePaidDotRoute14.reserve_denied routed correct (copy_room bound) (Nat.le_of_not_gt enoughCopy) low
    apply short_of im room fresh ran rfl
    · change funds - 8 * capacity cursor.config.alphabet < 8 * capacity cursor.config.alphabet
      unfold domainCost at low
      omega
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      change funds - 8 * capacity cursor.config.alphabet + 8 * capacity cursor.config.alphabet = funds
      omega
  rename_i enoughDomain
  have remove : cursor.config.dotMatchesNewline = false := by
    cases h : cursor.config.dotMatchesNewline with
    | false => rfl
    | true =>
      simp [price,beforeGrowth,NativeAtomDot14.debit,h] at short
      omega
  split
  · rename_i low
    obtain ⟨made,d,scratch,borrowed,frame,left,_,_,ran⟩ :=
      NativePaidDotRoute14.singleton_denied routed remove correct bound
        (Nat.le_of_not_gt enoughDomain) (show funds - domainCost cursor.config.alphabet < 8 by omega)
    apply short_of im room fresh ran rfl
    · change funds - domainCost cursor.config.alphabet < 8
      omega
    · rw [NativePlacementPay14.domain_cost]
      exact Nat.sub_add_cancel (Nat.le_of_not_gt enoughDomain)
  · rename_i enoughSingle
    have before : beforeGrowth cursor.config.alphabet cursor.config.dotMatchesNewline ≤ funds := by
      simp [beforeGrowth,remove]
      omega
    obtain ⟨steps,_,ran,_⟩ := NativePaidDotRoute14.growth_denied routed remove correct space before short
    apply short_of im room fresh ran rfl
    · change funds - beforeGrowth cursor.config.alphabet cursor.config.dotMatchesNewline < 32
      unfold price at short
      rw [remove] at short ⊢
      simp only [NativeAtomDot14.debit,Bool.false_eq_true,↓reduceIte] at short
      omega
    · rw [NativePlacementPay14.Stages.paidRequests,List.map_append,List.sum_append,
        NativePlacementPay14.domain_cost]
      change funds - beforeGrowth cursor.config.alphabet cursor.config.dotMatchesNewline +
        (domainCost cursor.config.alphabet + 8) = funds
      rw [beforeGrowth,remove] at before ⊢
      exact Nat.sub_add_cancel before

theorem execute (room : classRoom b cap) (fresh : VacantAbove b cap s)
    (valid : a.Valid) (live : read cell r = some cursor) (exclusive : r.loan.kind = .exclusive)
    (related : Related cursor) (width : cursor.input.utf8ByteSize < 2^64)
    {e : Entry} (found : peek cursor.input cursor.pos = some e) (isDot : e.character = '.')
    (space : frontier a.limit cursor.config.alphabet cursor.config.dotMatchesNewline < 2^63)
    (funds : Nat) :
    if price cursor.config.alphabet cursor.config.dotMatchesNewline ≤ funds then
      Funded im b cap a s r cell funds cursor
    else Short im b cap a s r cell funds cursor (denialLine cursor.config funds) := by
  split
  · exact funded im room fresh valid live exclusive related width found isDot (by assumption) space
  · exact denied im room fresh valid live exclusive related width found isDot (by omega) space

end RegexRel.SourceMatch.Trust.NativePaidRepeatExit14
