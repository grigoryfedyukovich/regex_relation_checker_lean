import RegexRel.OneReader.SizeRecRun

namespace RegexRel.OneReader.SizeRec
set_option maxRecDepth 22000
@[simp] theorem requiredAt0 : requiredCode[0]? = some ({ body := [], last := End.call ⟨0, []⟩ "count_states" [Arg.at ⟨1, []⟩, Arg.at ⟨2, []⟩, Arg.nat 1] 1 }) := rfl
@[simp] theorem requiredAt1 : requiredCode[1]? = some ({ body := [], last := End.ret }) := rfl
@[simp] theorem countAt0 : countCode[0]? = some ({ body := [(⟨4, []⟩, Rhs.op "Gt" [Arg.at ⟨3, []⟩, Arg.named "nfa::MAX_AST_DEPTH"])], last := End.switch (Arg.at ⟨4, []⟩) [(0, 2)] (some 1) }) := rfl
@[simp] theorem countAt1 : countCode[1]? = some ({ body := [(⟨5, []⟩, Rhs.make "DepthLimit" []), (⟨0, []⟩, Rhs.make "Err" [Arg.at ⟨5, []⟩])], last := End.goto 46 }) := rfl
@[simp] theorem countAt2 : countCode[2]? = some ({ body := [(⟨7, []⟩, Rhs.ref ⟨1, [Step.deref, Step.field 0]⟩), (⟨8, []⟩, Rhs.disc ⟨7, [Step.deref]⟩)], last := End.switch (Arg.at ⟨8, []⟩) [(3, 6), (4, 5), (5, 4)] (some 3) }) := rfl
@[simp] theorem countAt3 : countCode[3]? = some ({ body := [(⟨6, []⟩, Rhs.use (Arg.nat 2))], last := End.goto 43 }) := rfl
@[simp] theorem countAt4 : countCode[4]? = some ({ body := [(⟨26, []⟩, Rhs.ref ⟨7, [Step.deref, Step.variant "Repeat", Step.field 0]⟩), (⟨27, []⟩, Rhs.ref ⟨7, [Step.deref, Step.variant "Repeat", Step.field 1]⟩), (⟨28, []⟩, Rhs.ref ⟨7, [Step.deref, Step.variant "Repeat", Step.field 2]⟩), (⟨32, []⟩, Rhs.disc ⟨28, [Step.deref]⟩)], last := End.switch (Arg.at ⟨32, []⟩) [(0, 22), (1, 23)] (some 13) }) := rfl
@[simp] theorem countAt5 : countCode[5]? = some ({ body := [(⟨18, []⟩, Rhs.ref ⟨7, [Step.deref, Step.variant "Alt", Step.field 0]⟩)], last := End.goto 16 }) := rfl
@[simp] theorem countAt6 : countCode[6]? = some ({ body := [(⟨9, []⟩, Rhs.ref ⟨7, [Step.deref, Step.variant "Concat", Step.field 0]⟩), (⟨10, []⟩, Rhs.ref ⟨9, []⟩), (⟨68, []⟩, Rhs.use (Arg.at ⟨10, [Step.deref]⟩))], last := End.call ⟨11, []⟩ "Vec::<Expr>::is_empty" [Arg.at ⟨68, []⟩] 7 }) := rfl
@[simp] theorem countAt7 : countCode[7]? = some ({ body := [], last := End.switch (Arg.at ⟨11, []⟩) [(0, 9)] (some 8) }) := rfl
@[simp] theorem countAt8 : countCode[8]? = some ({ body := [(⟨18, []⟩, Rhs.ref ⟨7, [Step.deref, Step.variant "Concat", Step.field 0]⟩)], last := End.goto 16 }) := rfl
@[simp] theorem countAt9 : countCode[9]? = some ({ body := [], last := End.call ⟨14, []⟩ "<Vec<Expr> as Deref>::deref" [Arg.at ⟨9, []⟩] 10 }) := rfl
@[simp] theorem countAt10 : countCode[10]? = some ({ body := [], last := End.call ⟨13, []⟩ "sum_states" [Arg.nat 0, Arg.at ⟨14, []⟩, Arg.at ⟨2, []⟩, Arg.at ⟨3, []⟩] 11 }) := rfl
@[simp] theorem countAt11 : countCode[11]? = some ({ body := [], last := End.call ⟨12, []⟩ "<Result<usize, NfaBuildError> as Try>::branch" [Arg.at ⟨13, []⟩] 12 }) := rfl
@[simp] theorem countAt12 : countCode[12]? = some ({ body := [(⟨15, []⟩, Rhs.disc ⟨12, []⟩)], last := End.switch (Arg.at ⟨15, []⟩) [(0, 14), (1, 15)] (some 13) }) := rfl
@[simp] theorem countAt13 : countCode[13]? = some ({ body := [], last := End.stop }) := rfl
@[simp] theorem countAt14 : countCode[14]? = some ({ body := [(⟨17, []⟩, Rhs.use (Arg.at ⟨12, [Step.variant "Continue", Step.field 0]⟩)), (⟨6, []⟩, Rhs.use (Arg.at ⟨17, []⟩))], last := End.goto 43 }) := rfl
@[simp] theorem countAt15 : countCode[15]? = some ({ body := [(⟨16, []⟩, Rhs.use (Arg.at ⟨12, [Step.variant "Break", Step.field 0]⟩))], last := End.call ⟨0, []⟩ "<Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual" [Arg.at ⟨16, []⟩] 46 }) := rfl
@[simp] theorem countAt16 : countCode[16]? = some ({ body := [(⟨22, []⟩, Rhs.use (Arg.at ⟨18, []⟩))], last := End.call ⟨21, []⟩ "<Vec<Expr> as Deref>::deref" [Arg.at ⟨22, []⟩] 17 }) := rfl
@[simp] theorem countAt17 : countCode[17]? = some ({ body := [], last := End.call ⟨20, []⟩ "sum_states" [Arg.nat 2, Arg.at ⟨21, []⟩, Arg.at ⟨2, []⟩, Arg.at ⟨3, []⟩] 18 }) := rfl
@[simp] theorem countAt18 : countCode[18]? = some ({ body := [], last := End.call ⟨19, []⟩ "<Result<usize, NfaBuildError> as Try>::branch" [Arg.at ⟨20, []⟩] 19 }) := rfl
@[simp] theorem countAt19 : countCode[19]? = some ({ body := [(⟨23, []⟩, Rhs.disc ⟨19, []⟩)], last := End.switch (Arg.at ⟨23, []⟩) [(0, 20), (1, 21)] (some 13) }) := rfl
@[simp] theorem countAt20 : countCode[20]? = some ({ body := [(⟨25, []⟩, Rhs.use (Arg.at ⟨19, [Step.variant "Continue", Step.field 0]⟩)), (⟨6, []⟩, Rhs.use (Arg.at ⟨25, []⟩))], last := End.goto 43 }) := rfl
@[simp] theorem countAt21 : countCode[21]? = some ({ body := [(⟨24, []⟩, Rhs.use (Arg.at ⟨19, [Step.variant "Break", Step.field 0]⟩))], last := End.call ⟨0, []⟩ "<Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual" [Arg.at ⟨24, []⟩] 46 }) := rfl
@[simp] theorem countAt22 : countCode[22]? = some ({ body := [(⟨41, []⟩, Rhs.use (Arg.at ⟨27, [Step.deref]⟩))], last := End.call ⟨40, []⟩ "<usize as Ord>::max" [Arg.at ⟨41, []⟩, Arg.nat 1] 26 }) := rfl
@[simp] theorem countAt23 : countCode[23]? = some ({ body := [(⟨33, []⟩, Rhs.ref ⟨28, [Step.deref, Step.variant "Some", Step.field 0]⟩), (⟨35, []⟩, Rhs.use (Arg.at ⟨27, [Step.deref]⟩)), (⟨36, []⟩, Rhs.use (Arg.at ⟨33, [Step.deref]⟩))], last := End.call ⟨34, []⟩ "<usize as Ord>::max" [Arg.at ⟨35, []⟩, Arg.at ⟨36, []⟩] 24 }) := rfl
@[simp] theorem countAt24 : countCode[24]? = some ({ body := [(⟨38, []⟩, Rhs.use (Arg.at ⟨33, [Step.deref]⟩)), (⟨39, []⟩, Rhs.use (Arg.at ⟨27, [Step.deref]⟩))], last := End.call ⟨37, []⟩ "core::num::<impl usize>::saturating_sub" [Arg.at ⟨38, []⟩, Arg.at ⟨39, []⟩] 25 }) := rfl
@[simp] theorem countAt25 : countCode[25]? = some ({ body := [(⟨31, []⟩, Rhs.make "" [Arg.at ⟨34, []⟩, Arg.at ⟨37, []⟩])], last := End.goto 27 }) := rfl
@[simp] theorem countAt26 : countCode[26]? = some ({ body := [(⟨31, []⟩, Rhs.make "" [Arg.at ⟨40, []⟩, Arg.nat 1])], last := End.goto 27 }) := rfl
@[simp] theorem countAt27 : countCode[27]? = some ({ body := [(⟨29, []⟩, Rhs.use (Arg.at ⟨31, [Step.field 0]⟩)), (⟨30, []⟩, Rhs.use (Arg.at ⟨31, [Step.field 1]⟩)), (⟨43, []⟩, Rhs.op "Eq" [Arg.at ⟨29, []⟩, Arg.nat 0])], last := End.switch (Arg.at ⟨43, []⟩) [(0, 29)] (some 28) }) := rfl
@[simp] theorem countAt28 : countCode[28]? = some ({ body := [(⟨42, []⟩, Rhs.use (Arg.nat 0))], last := End.goto 35 }) := rfl
@[simp] theorem countAt29 : countCode[29]? = some ({ body := [(⟨69, []⟩, Rhs.use (Arg.at ⟨26, [Step.deref]⟩)), (⟨70, []⟩, Rhs.cast (Cast.boxDeref "ast::Expr") (Arg.at ⟨69, [Step.field 0]⟩)), (⟨71, []⟩, Rhs.cast (Cast.erasePointer) (Arg.at ⟨70, []⟩)), (⟨72, []⟩, Rhs.cast (Cast.pointerAddress) (Arg.at ⟨71, []⟩)), (⟨73, []⟩, Rhs.wordOp "Sub" 64 (Arg.alignment "ast::Expr") (Arg.nat 1)), (⟨74, []⟩, Rhs.op "BitAnd" [Arg.at ⟨72, []⟩, Arg.at ⟨73, []⟩]), (⟨75, []⟩, Rhs.op "Eq" [Arg.at ⟨74, []⟩, Arg.nat 0])], last := End.check true (Arg.at ⟨75, []⟩) 47 }) := rfl
@[simp] theorem countAt30 : countCode[30]? = some ({ body := [(⟨47, []⟩, Rhs.use (Arg.at ⟨48, [Step.field 0]⟩))], last := End.call ⟨45, []⟩ "count_states" [Arg.at ⟨46, []⟩, Arg.at ⟨2, []⟩, Arg.at ⟨47, []⟩] 31 }) := rfl
@[simp] theorem countAt31 : countCode[31]? = some ({ body := [], last := End.call ⟨44, []⟩ "<Result<usize, NfaBuildError> as Try>::branch" [Arg.at ⟨45, []⟩] 32 }) := rfl
@[simp] theorem countAt32 : countCode[32]? = some ({ body := [(⟨49, []⟩, Rhs.disc ⟨44, []⟩)], last := End.switch (Arg.at ⟨49, []⟩) [(0, 33), (1, 34)] (some 13) }) := rfl
@[simp] theorem countAt33 : countCode[33]? = some ({ body := [(⟨51, []⟩, Rhs.use (Arg.at ⟨44, [Step.variant "Continue", Step.field 0]⟩)), (⟨42, []⟩, Rhs.use (Arg.at ⟨51, []⟩))], last := End.goto 35 }) := rfl
@[simp] theorem countAt34 : countCode[34]? = some ({ body := [(⟨50, []⟩, Rhs.use (Arg.at ⟨44, [Step.variant "Break", Step.field 0]⟩))], last := End.call ⟨0, []⟩ "<Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual" [Arg.at ⟨50, []⟩] 46 }) := rfl
@[simp] theorem countAt35 : countCode[35]? = some ({ body := [(⟨57, []⟩, Rhs.use (Arg.at ⟨42, []⟩))], last := End.call ⟨56, []⟩ "core::num::<impl usize>::checked_mul" [Arg.at ⟨57, []⟩, Arg.at ⟨29, []⟩] 36 }) := rfl
@[simp] theorem countAt36 : countCode[36]? = some ({ body := [(⟨59, []⟩, Rhs.ref ⟨30, []⟩), (⟨58, []⟩, Rhs.make "{closure@src/nfa.rs:376:27: 376:35}" [Arg.at ⟨59, []⟩])], last := End.call ⟨55, []⟩ "std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:376:27: 376:35}>" [Arg.at ⟨56, []⟩, Arg.at ⟨58, []⟩] 37 }) := rfl
@[simp] theorem countAt37 : countCode[37]? = some ({ body := [], last := End.call ⟨54, []⟩ "std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:377:27: 377:35}>" [Arg.at ⟨55, []⟩, Arg.named "ZeroSized: {closure@src/nfa.rs:377:27: 377:35}"] 38 }) := rfl
@[simp] theorem countAt38 : countCode[38]? = some ({ body := [(⟨60, []⟩, Rhs.make "StateLimit" [])], last := End.call ⟨53, []⟩ "std::option::Option::<usize>::ok_or::<NfaBuildError>" [Arg.at ⟨54, []⟩, Arg.at ⟨60, []⟩] 39 }) := rfl
@[simp] theorem countAt39 : countCode[39]? = some ({ body := [], last := End.call ⟨52, []⟩ "<Result<usize, NfaBuildError> as Try>::branch" [Arg.at ⟨53, []⟩] 40 }) := rfl
@[simp] theorem countAt40 : countCode[40]? = some ({ body := [(⟨61, []⟩, Rhs.disc ⟨52, []⟩)], last := End.switch (Arg.at ⟨61, []⟩) [(0, 41), (1, 42)] (some 13) }) := rfl
@[simp] theorem countAt41 : countCode[41]? = some ({ body := [(⟨63, []⟩, Rhs.use (Arg.at ⟨52, [Step.variant "Continue", Step.field 0]⟩)), (⟨6, []⟩, Rhs.use (Arg.at ⟨63, []⟩))], last := End.goto 43 }) := rfl
@[simp] theorem countAt42 : countCode[42]? = some ({ body := [(⟨62, []⟩, Rhs.use (Arg.at ⟨52, [Step.variant "Break", Step.field 0]⟩))], last := End.call ⟨0, []⟩ "<Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual" [Arg.at ⟨62, []⟩] 46 }) := rfl
@[simp] theorem countAt43 : countCode[43]? = some ({ body := [(⟨65, []⟩, Rhs.use (Arg.at ⟨6, []⟩)), (⟨64, []⟩, Rhs.op "Gt" [Arg.at ⟨65, []⟩, Arg.at ⟨2, []⟩])], last := End.switch (Arg.at ⟨64, []⟩) [(0, 45)] (some 44) }) := rfl
@[simp] theorem countAt44 : countCode[44]? = some ({ body := [(⟨66, []⟩, Rhs.make "StateLimit" []), (⟨0, []⟩, Rhs.make "Err" [Arg.at ⟨66, []⟩])], last := End.goto 46 }) := rfl
@[simp] theorem countAt45 : countCode[45]? = some ({ body := [(⟨67, []⟩, Rhs.use (Arg.at ⟨6, []⟩)), (⟨0, []⟩, Rhs.make "Ok" [Arg.at ⟨67, []⟩])], last := End.goto 46 }) := rfl
@[simp] theorem countAt46 : countCode[46]? = some ({ body := [], last := End.ret }) := rfl
@[simp] theorem countAt47 : countCode[47]? = some ({ body := [(⟨76, []⟩, Rhs.cast (Cast.erasePointer) (Arg.at ⟨70, []⟩)), (⟨77, []⟩, Rhs.cast (Cast.pointerAddress) (Arg.at ⟨76, []⟩)), (⟨78, []⟩, Rhs.op "Eq" [Arg.at ⟨77, []⟩, Arg.nat 0]), (⟨79, []⟩, Rhs.op "BitAnd" [Arg.at ⟨78, []⟩, Arg.bool true]), (⟨80, []⟩, Rhs.op "Not" [Arg.at ⟨79, []⟩])], last := End.check true (Arg.at ⟨80, []⟩) 48 }) := rfl
@[simp] theorem countAt48 : countCode[48]? = some ({ body := [(⟨46, []⟩, Rhs.ref ⟨70, [Step.deref]⟩), (⟨48, []⟩, Rhs.wordOp "AddWithOverflow" 64 (Arg.at ⟨3, []⟩) (Arg.nat 1))], last := End.check false (Arg.at ⟨48, [Step.field 1]⟩) 30 }) := rfl
@[simp] theorem addJointsAt0 : addJointsCode[0]? = some ({ body := [(⟨4, []⟩, Rhs.use (Arg.at ⟨1, [Step.field 0]⟩)), (⟨3, []⟩, Rhs.use (Arg.at ⟨4, [Step.deref]⟩))], last := End.call ⟨0, []⟩ "core::num::<impl usize>::checked_add" [Arg.at ⟨2, []⟩, Arg.at ⟨3, []⟩] 1 }) := rfl
@[simp] theorem addJointsAt1 : addJointsCode[1]? = some ({ body := [], last := End.ret }) := rfl
@[simp] theorem addPairAt0 : addPairCode[0]? = some ({ body := [], last := End.call ⟨0, []⟩ "core::num::<impl usize>::checked_add" [Arg.at ⟨2, []⟩, Arg.nat 2] 1 }) := rfl
@[simp] theorem addPairAt1 : addPairCode[1]? = some ({ body := [], last := End.ret }) := rfl
@[simp] theorem sumAt0 : sumCode[0]? = some ({ body := [(⟨5, []⟩, Rhs.use (Arg.at ⟨1, []⟩))], last := End.call ⟨6, []⟩ "<&[Expr] as IntoIterator>::into_iter" [Arg.at ⟨2, []⟩] 1 }) := rfl
@[simp] theorem sumAt1 : sumCode[1]? = some ({ body := [(⟨7, []⟩, Rhs.use (Arg.at ⟨6, []⟩))], last := End.goto 2 }) := rfl
@[simp] theorem sumAt2 : sumCode[2]? = some ({ body := [(⟨9, []⟩, Rhs.ref ⟨7, []⟩)], last := End.call ⟨8, []⟩ "<std::slice::Iter<'_, Expr> as Iterator>::next" [Arg.at ⟨9, []⟩] 3 }) := rfl
@[simp] theorem sumAt3 : sumCode[3]? = some ({ body := [(⟨10, []⟩, Rhs.disc ⟨8, []⟩)], last := End.switch (Arg.at ⟨10, []⟩) [(0, 6), (1, 5)] (some 4) }) := rfl
@[simp] theorem sumAt4 : sumCode[4]? = some ({ body := [], last := End.stop }) := rfl
@[simp] theorem sumAt5 : sumCode[5]? = some ({ body := [(⟨11, []⟩, Rhs.use (Arg.at ⟨8, [Step.variant "Some", Step.field 0]⟩)), (⟨15, []⟩, Rhs.use (Arg.at ⟨5, []⟩)), (⟨19, []⟩, Rhs.wordOp "AddWithOverflow" 64 (Arg.at ⟨4, []⟩) (Arg.nat 1))], last := End.check false (Arg.at ⟨19, [Step.field 1]⟩) 7 }) := rfl
@[simp] theorem sumAt6 : sumCode[6]? = some ({ body := [(⟨30, []⟩, Rhs.use (Arg.at ⟨5, []⟩)), (⟨0, []⟩, Rhs.make "Ok" [Arg.at ⟨30, []⟩])], last := End.goto 18 }) := rfl
@[simp] theorem sumAt7 : sumCode[7]? = some ({ body := [(⟨18, []⟩, Rhs.use (Arg.at ⟨19, [Step.field 0]⟩))], last := End.call ⟨17, []⟩ "count_states" [Arg.at ⟨11, []⟩, Arg.at ⟨3, []⟩, Arg.at ⟨18, []⟩] 8 }) := rfl
@[simp] theorem sumAt8 : sumCode[8]? = some ({ body := [], last := End.call ⟨16, []⟩ "<Result<usize, NfaBuildError> as Try>::branch" [Arg.at ⟨17, []⟩] 9 }) := rfl
@[simp] theorem sumAt9 : sumCode[9]? = some ({ body := [(⟨20, []⟩, Rhs.disc ⟨16, []⟩)], last := End.switch (Arg.at ⟨20, []⟩) [(0, 10), (1, 11)] (some 4) }) := rfl
@[simp] theorem sumAt10 : sumCode[10]? = some ({ body := [(⟨22, []⟩, Rhs.use (Arg.at ⟨16, [Step.variant "Continue", Step.field 0]⟩))], last := End.call ⟨14, []⟩ "core::num::<impl usize>::checked_add" [Arg.at ⟨15, []⟩, Arg.at ⟨22, []⟩] 12 }) := rfl
@[simp] theorem sumAt11 : sumCode[11]? = some ({ body := [(⟨21, []⟩, Rhs.use (Arg.at ⟨16, [Step.variant "Break", Step.field 0]⟩))], last := End.call ⟨0, []⟩ "<Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual" [Arg.at ⟨21, []⟩] 18 }) := rfl
@[simp] theorem sumAt12 : sumCode[12]? = some ({ body := [(⟨23, []⟩, Rhs.make "StateLimit" [])], last := End.call ⟨13, []⟩ "std::option::Option::<usize>::ok_or::<NfaBuildError>" [Arg.at ⟨14, []⟩, Arg.at ⟨23, []⟩] 13 }) := rfl
@[simp] theorem sumAt13 : sumCode[13]? = some ({ body := [], last := End.call ⟨12, []⟩ "<Result<usize, NfaBuildError> as Try>::branch" [Arg.at ⟨13, []⟩] 14 }) := rfl
@[simp] theorem sumAt14 : sumCode[14]? = some ({ body := [(⟨24, []⟩, Rhs.disc ⟨12, []⟩)], last := End.switch (Arg.at ⟨24, []⟩) [(0, 15), (1, 16)] (some 4) }) := rfl
@[simp] theorem sumAt15 : sumCode[15]? = some ({ body := [(⟨26, []⟩, Rhs.use (Arg.at ⟨12, [Step.variant "Continue", Step.field 0]⟩)), (⟨5, []⟩, Rhs.use (Arg.at ⟨26, []⟩)), (⟨28, []⟩, Rhs.use (Arg.at ⟨5, []⟩)), (⟨27, []⟩, Rhs.op "Gt" [Arg.at ⟨28, []⟩, Arg.at ⟨3, []⟩])], last := End.switch (Arg.at ⟨27, []⟩) [(0, 2)] (some 17) }) := rfl
@[simp] theorem sumAt16 : sumCode[16]? = some ({ body := [(⟨25, []⟩, Rhs.use (Arg.at ⟨12, [Step.variant "Break", Step.field 0]⟩))], last := End.call ⟨0, []⟩ "<Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual" [Arg.at ⟨25, []⟩] 18 }) := rfl
@[simp] theorem sumAt17 : sumCode[17]? = some ({ body := [(⟨29, []⟩, Rhs.make "StateLimit" []), (⟨0, []⟩, Rhs.make "Err" [Arg.at ⟨29, []⟩])], last := End.goto 18 }) := rfl
@[simp] theorem sumAt18 : sumCode[18]? = some ({ body := [], last := End.ret }) := rfl
end RegexRel.OneReader.SizeRec
