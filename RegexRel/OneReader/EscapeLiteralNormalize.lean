import RegexRel.OneReader.EscapeLiteralSteps

namespace RegexRel.OneReader.EscapeLiteral.ConstructorWorld
open EscapeLiteralCode
open RustCharsetPrimitives
open RustCharsetNormalize (lexOrder)
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option pp.deepTerms false
def normalizationCode : List Code := [{ body := [(⟨4, []⟩, Rhs.ref ⟨1, []⟩)],    last := End.call              ⟨3, []⟩              "<Vec<Interval> as DerefMut>::deref_mut"              [Arg.at ⟨4, []⟩]              1 },  { body := [],    last := End.call              ⟨2, []⟩              "std::slice::<impl [Interval]>::sort_by_key::<(u32, u32), {closure@src/charset.rs:54:31: 54:41}>"              [Arg.at ⟨3, []⟩,               Arg.named "ZeroSized: {closure@src/charset.rs:54:31: 54:41}"]              2 },  { body := [(⟨7, []⟩, Rhs.ref ⟨1, []⟩)],    last := End.call              ⟨6, []⟩              "Vec::<Interval>::len"              [Arg.at ⟨7, []⟩]              3 },  { body := [],    last := End.call              ⟨5, []⟩              "Vec::<Interval>::with_capacity"              [Arg.at ⟨6, []⟩]              4 },  { body := [(⟨9, []⟩,              Rhs.use (Arg.at ⟨1, []⟩))],    last := End.call              ⟨8, []⟩              "<Vec<Interval> as IntoIterator>::into_iter"              [Arg.at ⟨9, []⟩]              5 },  { body := [(⟨10, []⟩,              Rhs.use (Arg.at ⟨8, []⟩))],    last := End.goto 6 },  { body := [(⟨12, []⟩, Rhs.ref ⟨10, []⟩)],    last := End.call              ⟨11, []⟩              "<std::vec::IntoIter<Interval> as Iterator>::next"              [Arg.at ⟨12, []⟩]              7 },  { body := [(⟨13, []⟩, Rhs.disc ⟨11, []⟩)],    last := End.switch              (Arg.at ⟨13, []⟩)              [(0, 10), (1, 9)]              (some 8) },  { body := [], last := End.stop },  { body := [(⟨14, []⟩,              Rhs.use                (Arg.at                  ⟨11, [Step.variant "Some", Step.field 0]⟩)),             (⟨17, []⟩, Rhs.ref ⟨5, []⟩)],    last := End.call              ⟨16, []⟩              "<Vec<Interval> as DerefMut>::deref_mut"              [Arg.at ⟨17, []⟩]              11 },  { body := [], last := End.drop ⟨10, []⟩ 18 },  { body := [],    last := End.call              ⟨15, []⟩              "core::slice::<impl [Interval]>::last_mut"              [Arg.at ⟨16, []⟩]              12 },  { body := [(⟨18, []⟩, Rhs.disc ⟨15, []⟩)],    last := End.switch              (Arg.at ⟨18, []⟩)              [(1, 13), (0, 17)]              (some 8) },  { body := [(⟨19, []⟩,              Rhs.use                (Arg.at                  ⟨15, [Step.variant "Some", Step.field 0]⟩)),             (⟨21, []⟩,              Rhs.use                (Arg.at ⟨14, [Step.field 0]⟩)),             (⟨23, []⟩,              Rhs.use                (Arg.at                  ⟨19, [Step.deref, Step.field 1]⟩))],    last := End.call              ⟨22, []⟩              "core::num::<impl u32>::saturating_add"              [Arg.at ⟨23, []⟩, Arg.nat 1]              14 },  { body := [(⟨20, []⟩,              Rhs.op                "Le"                [Arg.at ⟨21, []⟩,                 Arg.at ⟨22, []⟩])],    last := End.switch (Arg.at ⟨20, []⟩) [(0, 17)] (some 15) },  { body := [(⟨25, []⟩,              Rhs.use                (Arg.at                  ⟨19, [Step.deref, Step.field 1]⟩)),             (⟨26, []⟩,              Rhs.use                (Arg.at ⟨14, [Step.field 1]⟩))],    last := End.call              ⟨24, []⟩              "<u32 as Ord>::max"              [Arg.at ⟨25, []⟩,               Arg.at ⟨26, []⟩]              16 },  { body := [(⟨19, [Step.deref, Step.field 1]⟩,              Rhs.use (Arg.at ⟨24, []⟩))],    last := End.goto 6 },  { body := [(⟨28, []⟩, Rhs.ref ⟨5, []⟩)],    last := End.call              ⟨27, []⟩              "Vec::<Interval>::push"              [Arg.at ⟨28, []⟩,               Arg.at ⟨14, []⟩]              6 },  { body := [(⟨29, []⟩,              Rhs.use (Arg.at ⟨5, []⟩)),             (⟨0, []⟩,              Rhs.make "CharSet" [Arg.at ⟨29, []⟩])],    last := End.ret }]

theorem normalizationLowered {img : Array String} (ok : AlphabetUniverse.check img = true) :
    compile AlphabetUniverse.normalizeCapture.text = some normalizationCode :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2

theorem normalizeKey_word (s : Store) :
    sortValues s (wordRaw.map CharSets.interval) = some (wordRaw.map CharSets.interval) := by
  have keys : (wordRaw.map CharSets.interval).mapM (fun v => (sortKey s v).map (·,v)) =
      some (wordRaw.map fun i => (i,CharSets.interval i)) := by
    simp [wordRaw,List.mapM_cons,sortKey_exact]
  have sorted : (wordRaw.map fun i => (i,CharSets.interval i)).Pairwise
      (fun a b => lexOrder a.1 b.1) := by decide
  unfold sortValues
  rw [keys]
  change some (((wordRaw.map fun i => (i,CharSets.interval i)).mergeSort
      (fun a b => lexOrder a.1 b.1)).map Prod.snd) = _
  rw [List.mergeSort_of_pairwise sorted]
  simp

theorem normalizeKey_space (s : Store) :
    sortValues s (spaceRaw.map CharSets.interval) = some (spaceRaw.map CharSets.interval) := by
  have keys : (spaceRaw.map CharSets.interval).mapM (fun v => (sortKey s v).map (·,v)) =
      some (spaceRaw.map fun i => (i,CharSets.interval i)) := by
    simp [spaceRaw,List.mapM_cons,sortKey_exact]
  have sorted : (spaceRaw.map fun i => (i,CharSets.interval i)).Pairwise
      (fun a b => lexOrder a.1 b.1) := by decide
  unfold sortValues
  rw [keys]
  change some (((spaceRaw.map fun i => (i,CharSets.interval i)).mergeSort
      (fun a b => lexOrder a.1 b.1)).map Prod.snd) = _
  rw [List.mergeSort_of_pairwise sorted]
  simp

theorem word_raw : word = wordRaw := by
  have sorted : wordRaw.Pairwise (fun a b => lexOrder a b) := by decide
  unfold word RustCharsetNormalize.normalizeIntervals RustCharsetNormalize.sortIntervals
  rw [List.mergeSort_of_pairwise sorted]
  rfl

theorem space_raw : space = spaceRaw := by
  have sorted : spaceRaw.Pairwise (fun a b => lexOrder a b) := by decide
  unfold space RustCharsetNormalize.normalizeIntervals RustCharsetNormalize.sortIntervals
  rw [List.mergeSort_of_pairwise sorted]
  rfl

theorem normalize_word_exact {img : Array String} (ok : AlphabetUniverse.check img = true) :
    runNormalize img (CharSets.vector wordRaw) = some (CharSets.charset word,.released) := by
  have ran : Within normalWorld normalizationCode 64 0 (normalizeFrame (CharSets.vector wordRaw))
      (fun t => t 0 = CharSets.charset word ∧ t 10 = .released) := by
    refine Within.back rfl (by decide) rfl ?_
    refine Within.back rfl (by decide) (by
      simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,Store.set,
        normalWorld,normalizeCalls,normalizeFrame,readRef,CharSets.vector,normalizeKey_word]
      <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_
    iterate 37 (refine Within.back rfl (by decide) rfl ?_)
    refine Within.done rfl rfl rfl ?_
    rw [word_raw]
    exact ⟨rfl,rfl⟩
  obtain ⟨t,⟨value,freed⟩,done⟩ := ran
  unfold runNormalize
  rw [ok,normalizationLowered ok]
  simp [guard,done,value,freed]

theorem normalize_space_exact {img : Array String} (ok : AlphabetUniverse.check img = true) :
    runNormalize img (CharSets.vector spaceRaw) = some (CharSets.charset space,.released) := by
  have ran : Within normalWorld normalizationCode 64 0 (normalizeFrame (CharSets.vector spaceRaw))
      (fun t => t 0 = CharSets.charset space ∧ t 10 = .released) := by
    refine Within.back rfl (by decide) rfl ?_
    refine Within.back rfl (by decide) (by
      simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,Store.set,
        normalWorld,normalizeCalls,normalizeFrame,readRef,CharSets.vector,normalizeKey_space]
      <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_
    iterate 21 (refine Within.back rfl (by decide) rfl ?_)
    refine Within.done rfl rfl rfl ?_
    rw [space_raw]
    exact ⟨rfl,rfl⟩
  obtain ⟨t,⟨value,freed⟩,done⟩ := ran
  unfold runNormalize
  rw [ok,normalizationLowered ok]
  simp [guard,done,value,freed]

theorem normalize_single_exact {img : Array String} (ok : AlphabetUniverse.check img = true)
    (i : Interval) :
    runNormalize img (CharSets.vector [i]) = some (CharSets.charset [i],.released) := by
  have keys (s : Store) : sortValues s [CharSets.interval i] = some [CharSets.interval i] := by
    simp [sortValues,List.mapM_cons,sortKey_exact]
  have ran : Within normalWorld normalizationCode 64 0 (normalizeFrame (CharSets.vector [i]))
      (fun t => t 0 = CharSets.charset [i] ∧ t 10 = .released) := by
    refine Within.back rfl (by decide) rfl ?_
    refine Within.back rfl (by decide) (by
      simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,Store.set,
        normalWorld,normalizeCalls,normalizeFrame,readRef,CharSets.vector,keys]
      <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_
    iterate 13 (refine Within.back rfl (by decide) rfl ?_)
    refine Within.done rfl rfl rfl ?_
    exact ⟨rfl,rfl⟩
  obtain ⟨t,⟨value,freed⟩,done⟩ := ran
  unfold runNormalize
  rw [ok,normalizationLowered ok]
  simp [guard,done,value,freed]

end RegexRel.OneReader.EscapeLiteral.ConstructorWorld
