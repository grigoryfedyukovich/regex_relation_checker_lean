module

public import RegexRel.SourceMatch.BuiltinPinSpec

/-! Each entry records the MIR signature and the ordered statements and terminator of every basic block. -/

@[expose] public section
namespace RegexRel.SourceMatch.BuiltinPin

open PublicPin (Body)

set_option maxRecDepth 4096

def pin4681 : Body :=
  ⟨4681, 4684, 4691, r###"fn abstraction::<impl at src/abstraction.rs:690:1: 690:58>::new() -> AbstractionBackend<AutomataBackend> {"###, 1, [
    ⟨[], r###"_0 = AbstractionBackend::<AutomataBackend>::with_inner(const AutomataBackend) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin4693 : Body :=
  ⟨4693, 4696, 4703, r###"fn abstraction::<impl at src/abstraction.rs:697:1: 697:70>::default() -> AbstractionBackend<AutomataBackend> {"###, 1, [
    ⟨[], r###"_0 = AbstractionBackend::<AutomataBackend>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin4715 : Body :=
  ⟨4715, 4720, 4724, r###"fn abstraction::<impl at src/abstraction.rs:703:1: 703:47>::with_inner_and_budget(_1: B, _2: usize) -> AbstractionBackend<B> {"###, 1, [
    ⟨[r###"_0 = AbstractionBackend::<B> { inner: copy _1, max_abstractions: copy _2 };"###], r###"return;"###⟩]⟩

def pin5218 : Body :=
  ⟨5218, 5222, 5226, r###"fn abstraction::<impl at src/abstraction.rs:812:1: 812:67>::name(_1: &AbstractionBackend<B>) -> &str {"###, 1, [
    ⟨[r###"_0 = const "abstraction";"###], r###"return;"###⟩]⟩

def pin5232 : Body :=
  ⟨5232, 5236, 5240, r###"fn abstraction::<impl at src/abstraction.rs:812:1: 812:67>::version(_1: &AbstractionBackend<B>) -> &str {"###, 1, [
    ⟨[r###"_0 = const "0.1.2";"###], r###"return;"###⟩]⟩

def pin7007 : Body :=
  ⟨7007, 7010, 7013, r###"fn analysis::<impl at src/analysis.rs:305:30: 305:37>::default() -> AutomataBackend {"###, 1, [
    ⟨[], r###"return;"###⟩]⟩

def pin7137 : Body :=
  ⟨7137, 7140, 7143, r###"fn analysis::<impl at src/analysis.rs:352:30: 352:37>::default() -> ReversalBackend {"###, 1, [
    ⟨[], r###"return;"###⟩]⟩

def pin7145 : Body :=
  ⟨7145, 7149, 7153, r###"fn analysis::<impl at src/analysis.rs:355:1: 355:41>::name(_1: &ReversalBackend) -> &str {"###, 1, [
    ⟨[r###"_0 = const "reversal";"###], r###"return;"###⟩]⟩

def pin7159 : Body :=
  ⟨7159, 7163, 7167, r###"fn analysis::<impl at src/analysis.rs:355:1: 355:41>::version(_1: &ReversalBackend) -> &str {"###, 1, [
    ⟨[r###"_0 = const "0.1.2";"###], r###"return;"###⟩]⟩

def pin7173 : Body :=
  ⟨7173, 7177, 7181, r###"fn analysis::<impl at src/analysis.rs:355:1: 355:41>::orientation(_1: &ReversalBackend) -> &str {"###, 1, [
    ⟨[r###"_0 = const "auto";"###], r###"return;"###⟩]⟩

def pin7452 : Body :=
  ⟨7452, 7458, 7473, r###"fn reverse_string(_1: &str) -> std::string::String {"###, 1, [
    ⟨[], r###"_3 = core::str::<impl str>::chars(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_2 = <Chars<'_> as Iterator>::rev(move _3) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = <Rev<Chars<'_>> as Iterator>::collect::<std::string::String>(move _2) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin7475 : Body :=
  ⟨7475, 7489, 7526, r###"fn map_reversed_result(_1: BackendResult) -> BackendResult {"###, 1, [
    ⟨[r###"_3 = &mut (_1.1: std::option::Option<std::string::String>);"###], r###"_2 = std::option::Option::<std::string::String>::as_mut(move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = discriminant(_2);"###], r###"switchInt(move _4) -> [1: bb2, 0: bb6, otherwise: bb7];"###⟩,
    ⟨[r###"_5 = move ((_2 as Some).0: &mut std::string::String);"###, r###"_8 = &(*_5);"###], r###"_7 = <std::string::String as Deref>::deref(move _8) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_6 = reverse_string(copy _7) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"drop((*_5)) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"(*_5) = move _6;"###], r###"goto -> bb6;"###⟩,
    ⟨[r###"_0 = move _1;"###], r###"return;"###⟩,
    ⟨[], r###"unreachable;"###⟩]⟩

def pin23196 : Body :=
  ⟨23196, 23199, 23202, r###"fn antichain::<impl at src/antichain.rs:887:30: 887:37>::default() -> AntichainBackend {"###, 1, [
    ⟨[], r###"return;"###⟩]⟩

def pin23204 : Body :=
  ⟨23204, 23208, 23212, r###"fn antichain::<impl at src/antichain.rs:890:1: 890:42>::name(_1: &AntichainBackend) -> &str {"###, 1, [
    ⟨[r###"_0 = const "antichain";"###], r###"return;"###⟩]⟩

def pin23218 : Body :=
  ⟨23218, 23222, 23226, r###"fn antichain::<impl at src/antichain.rs:890:1: 890:42>::version(_1: &AntichainBackend) -> &str {"###, 1, [
    ⟨[r###"_0 = const "0.1.2";"###], r###"return;"###⟩]⟩

def pin23264 : Body :=
  ⟨23264, 23270, 23279, r###"fn antimirov::<impl at src/antimirov.rs:34:10: 34:15>::clone(_1: &LinearForm) -> LinearForm {"###, 1, [
    ⟨[r###"_3 = &((*_1).0: std::vec::Vec<residual::Reg>);"###], r###"_2 = <Vec<Reg> as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_0 = LinearForm(move _2);"###], r###"return;"###⟩]⟩

def pin23318 : Body :=
  ⟨23318, 23325, 23334, r###"fn antimirov::<impl at src/antimirov.rs:34:28: 34:37>::eq(_1: &LinearForm, _2: &LinearForm) -> bool {"###, 1, [
    ⟨[r###"_3 = &((*_1).0: std::vec::Vec<residual::Reg>);"###, r###"_4 = &((*_2).0: std::vec::Vec<residual::Reg>);"###], r###"_0 = <Vec<Reg> as PartialEq>::eq(move _3, move _4) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin23336 : Body :=
  ⟨23336, 23342, 23350, r###"fn antimirov::<impl at src/antimirov.rs:34:39: 34:43>::hash(_1: &LinearForm, _2: &mut __H) -> () {"###, 1, [
    ⟨[r###"_3 = &((*_1).0: std::vec::Vec<residual::Reg>);"###], r###"_0 = <Vec<Reg> as Hash>::hash::<__H>(copy _3, copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin23352 : Body :=
  ⟨23352, 23356, 23364, r###"fn antimirov::<impl at src/antimirov.rs:37:1: 37:16>::empty() -> LinearForm {"###, 1, [
    ⟨[], r###"_1 = Vec::<Reg>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_0 = LinearForm(move _1);"###], r###"return;"###⟩]⟩

def pin23366 : Body :=
  ⟨23366, 23392, 23469, r###"fn antimirov::<impl at src/antimirov.rs:37:1: 37:16>::singleton(_1: Reg) -> LinearForm {"###, 1, [
    ⟨[r###"_9 = const false;"###, r###"_9 = const true;"###, r###"_4 = &_1;"###], r###"_3 = Reg::kind(move _4) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_5 = discriminant((*_3));"###], r###"switchInt(move _5) -> [0: bb3, otherwise: bb2];"###⟩,
    ⟨[r###"_2 = const false;"###], r###"goto -> bb4;"###⟩,
    ⟨[r###"_2 = const true;"###], r###"goto -> bb4;"###⟩,
    ⟨[], r###"switchInt(move _2) -> [0: bb6, otherwise: bb5];"###⟩,
    ⟨[], r###"_0 = LinearForm::empty() -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = Box::<[Reg; 1]>::new_uninit() -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_9 = const false;"###, r###"_8 = move _1;"###, r###"_10 = copy (_7.0: std::ptr::Unique<std::mem::MaybeUninit<[residual::Reg; 1]>>) as *const std::mem::MaybeUninit<[residual::Reg; 1]> (BoxDerefTransmute);"###, r###"_11 = copy _10 as *const () (PtrToPtr);"###, r###"_12 = copy _11 as usize (Transmute);"###, r###"_13 = Sub(const <std::mem::MaybeUninit<[residual::Reg; 1]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_14 = BitAnd(copy _12, copy _13);"###, r###"_15 = Eq(copy _14, const 0_usize);"###], r###"assert(copy _15, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[residual::Reg; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _12) -> [success: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_0 = LinearForm(move _6);"###], r###"goto -> bb9;"###⟩,
    ⟨[], r###"switchInt(copy _9) -> [0: bb10, otherwise: bb11];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"drop(_1) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_16 = copy _10 as *const () (PtrToPtr);"###, r###"_17 = copy _16 as usize (Transmute);"###, r###"_18 = Ne(const <std::mem::MaybeUninit<[residual::Reg; 1]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);"###, r###"_19 = Eq(copy _17, const 0_usize);"###, r###"_20 = BitAnd(copy _19, copy _18);"###, r###"_21 = Not(copy _20);"###], r###"assert(copy _21, "null pointer dereference occurred") -> [success: bb13, unwind unreachable];"###⟩,
    ⟨[r###"(((*_10).1: std::mem::ManuallyDrop<[residual::Reg; 1]>).0: [residual::Reg; 1]) = [move _8];"###], r###"_6 = std::boxed::box_assume_init_into_vec_unsafe::<Reg, 1>(copy _7) -> [return: bb8, unwind unreachable];"###⟩]⟩

def pin23471 : Body :=
  ⟨23471, 23476, 23484, r###"fn antimirov::<impl at src/antimirov.rs:37:1: 37:16>::is_empty(_1: &LinearForm) -> bool {"###, 1, [
    ⟨[r###"_2 = &((*_1).0: std::vec::Vec<residual::Reg>);"###], r###"_0 = Vec::<Reg>::is_empty(move _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin23486 : Body :=
  ⟨23486, 23494, 23511, r###"fn antimirov::<impl at src/antimirov.rs:37:1: 37:16>::nullable(_1: &LinearForm) -> bool {"###, 1, [
    ⟨[r###"_5 = &((*_1).0: std::vec::Vec<residual::Reg>);"###], r###"_4 = <Vec<Reg> as Deref>::deref(move _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = core::slice::<impl [Reg]>::iter(copy _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_2 = &mut _3;"###], r###"_0 = <std::slice::Iter<'_, Reg> as Iterator>::any::<for<'a> fn(&'a Reg) -> bool {Reg::nullable}>(move _2, Reg::nullable) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin23566 : Body :=
  ⟨23566, 23597, 23664, r###"fn antimirov::<impl at src/antimirov.rs:184:10: 184:15>::clone(_1: &RawForm) -> RawForm {"###, 1, [
    ⟨[r###"_2 = discriminant((*_1));"###], r###"switchInt(move _2) -> [0: bb6, 1: bb5, 2: bb4, 3: bb3, 4: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_11 = &(((*_1) as ThenAll).0: std::rc::Rc<antimirov::RawForm>);"###, r###"_12 = &(((*_1) as ThenAll).1: residual::Reg);"###], r###"_13 = <Rc<RawForm> as Clone>::clone(copy _11) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_9 = &(((*_1) as UnionMany).0: std::rc::Rc<std::vec::Vec<antimirov::RawForm>>);"###], r###"_10 = <Rc<Vec<RawForm>> as Clone>::clone(copy _9) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_5 = &(((*_1) as Union).0: std::rc::Rc<antimirov::RawForm>);"###, r###"_6 = &(((*_1) as Union).1: std::rc::Rc<antimirov::RawForm>);"###], r###"_7 = <Rc<RawForm> as Clone>::clone(copy _5) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_3 = &(((*_1) as Leaf).0: residual::Reg);"###], r###"_4 = <Reg as Clone>::clone(copy _3) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_0 = RawForm::Empty;"###], r###"goto -> bb13;"###⟩,
    ⟨[r###"_0 = RawForm::Leaf(move _4);"###], r###"goto -> bb13;"###⟩,
    ⟨[], r###"_8 = <Rc<RawForm> as Clone>::clone(copy _6) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_0 = RawForm::Union(move _7, move _8);"###], r###"goto -> bb13;"###⟩,
    ⟨[r###"_0 = RawForm::UnionMany(move _10);"###], r###"goto -> bb13;"###⟩,
    ⟨[], r###"_14 = <Reg as Clone>::clone(copy _12) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_0 = RawForm::ThenAll(move _13, move _14);"###], r###"goto -> bb13;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin23666 : Body :=
  ⟨23666, 23669, 23673, r###"fn antimirov::<impl at src/antimirov.rs:200:1: 200:13>::empty() -> RawForm {"###, 1, [
    ⟨[r###"_0 = RawForm::Empty;"###], r###"return;"###⟩]⟩

def pin23675 : Body :=
  ⟨23675, 23687, 23736, r###"fn antimirov::<impl at src/antimirov.rs:200:1: 200:13>::singleton(_1: Reg) -> RawForm {"###, 1, [
    ⟨[r###"_7 = const false;"###, r###"_7 = const true;"###, r###"_4 = &_1;"###], r###"_3 = Reg::kind(move _4) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_5 = discriminant((*_3));"###], r###"switchInt(move _5) -> [0: bb3, otherwise: bb2];"###⟩,
    ⟨[r###"_2 = const false;"###], r###"goto -> bb4;"###⟩,
    ⟨[r###"_2 = const true;"###], r###"goto -> bb4;"###⟩,
    ⟨[], r###"switchInt(move _2) -> [0: bb6, otherwise: bb5];"###⟩,
    ⟨[r###"_0 = RawForm::Empty;"###], r###"goto -> bb7;"###⟩,
    ⟨[r###"_7 = const false;"###, r###"_6 = move _1;"###, r###"_0 = RawForm::Leaf(move _6);"###], r###"goto -> bb7;"###⟩,
    ⟨[], r###"switchInt(copy _7) -> [0: bb8, otherwise: bb9];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"drop(_1) -> [return: bb8, unwind unreachable];"###⟩]⟩

def pin23738 : Body :=
  ⟨23738, 23756, 23823, r###"fn antimirov::<impl at src/antimirov.rs:200:1: 200:13>::union(_1: RawForm, _2: RawForm) -> RawForm {"###, 1, [
    ⟨[r###"_15 = const false;"###, r###"_14 = const false;"###, r###"_15 = const true;"###, r###"_14 = const true;"###, r###"_4 = &_1;"###, r###"_5 = &_2;"###, r###"_3 = (move _4, move _5);"###, r###"_12 = no_retag copy (_3.0: &antimirov::RawForm);"###, r###"_6 = discriminant((*_12));"###], r###"switchInt(move _6) -> [0: bb4, otherwise: bb1];"###⟩,
    ⟨[r###"_13 = no_retag copy (_3.1: &antimirov::RawForm);"###, r###"_7 = discriminant((*_13));"###], r###"switchInt(move _7) -> [0: bb3, otherwise: bb2];"###⟩,
    ⟨[r###"_15 = const false;"###, r###"_9 = move _1;"###], r###"_8 = Rc::<RawForm>::new(move _9) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_15 = const false;"###, r###"_0 = move _1;"###], r###"goto -> bb7;"###⟩,
    ⟨[r###"_14 = const false;"###, r###"_0 = move _2;"###], r###"goto -> bb7;"###⟩,
    ⟨[r###"_14 = const false;"###, r###"_11 = move _2;"###], r###"_10 = Rc::<RawForm>::new(move _11) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_0 = RawForm::Union(move _8, move _10);"###], r###"goto -> bb7;"###⟩,
    ⟨[], r###"switchInt(copy _14) -> [0: bb8, otherwise: bb10];"###⟩,
    ⟨[], r###"switchInt(copy _15) -> [0: bb9, otherwise: bb11];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"drop(_2) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_1) -> [return: bb9, unwind unreachable];"###⟩]⟩

def pin23825 : Body :=
  ⟨23825, 23862, 23988, r###"fn antimirov::<impl at src/antimirov.rs:200:1: 200:13>::union_many(_1: Vec<RawForm>) -> RawForm {"###, 1, [
    ⟨[r###"_23 = const false;"###, r###"_22 = const false;"###, r###"_4 = &_1;"###], r###"_3 = Vec::<RawForm>::len(move _4) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_2 = Vec::<RawForm>::with_capacity(move _3) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_23 = const true;"###], r###"_5 = <Vec<RawForm> as IntoIterator>::into_iter(copy _1) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move _5;"###], r###"goto -> bb4;"###⟩,
    ⟨[r###"_8 = &mut _6;"###], r###"_7 = <std::vec::IntoIter<RawForm> as Iterator>::next(copy _8) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_9 = discriminant(_7);"###], r###"switchInt(move _9) -> [0: bb8, 1: bb7, otherwise: bb6];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_22 = const true;"###, r###"_10 = move ((_7 as Some).0: antimirov::RawForm);"###, r###"_12 = discriminant(_10);"###], r###"switchInt(move _12) -> [0: bb10, otherwise: bb9];"###⟩,
    ⟨[], r###"drop(_6) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_11 = const false;"###], r###"goto -> bb11;"###⟩,
    ⟨[r###"_11 = const true;"###], r###"goto -> bb11;"###⟩,
    ⟨[], r###"switchInt(move _11) -> [0: bb12, otherwise: bb13];"###⟩,
    ⟨[r###"_14 = &mut _2;"###, r###"_22 = const false;"###, r###"_15 = move _10;"###], r###"_13 = Vec::<RawForm>::push(move _14, move _15) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy _22) -> [0: bb14, otherwise: bb23];"###⟩,
    ⟨[r###"_22 = const false;"###], r###"goto -> bb4;"###⟩,
    ⟨[r###"_17 = &_2;"###], r###"_16 = Vec::<RawForm>::len(move _17) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy _16) -> [0: bb19, 1: bb18, otherwise: bb17];"###⟩,
    ⟨[r###"_23 = const false;"###, r###"_21 = move _2;"###], r###"_20 = Rc::<Vec<RawForm>>::new(move _21) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[r###"_19 = &mut _2;"###], r###"_18 = Vec::<RawForm>::pop(move _19) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_0 = RawForm::Empty;"###], r###"goto -> bb25;"###⟩,
    ⟨[], r###"_0 = std::option::Option::<RawForm>::unwrap(move _18) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_0 = RawForm::UnionMany(move _20);"###], r###"goto -> bb25;"###⟩,
    ⟨[r###"_23 = const false;"###], r###"return;"###⟩,
    ⟨[], r###"drop(_10) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_2) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy _23) -> [0: bb22, otherwise: bb24];"###⟩]⟩

def pin23990 : Body :=
  ⟨23990, 24005, 24063, r###"fn antimirov::<impl at src/antimirov.rs:200:1: 200:13>::then_all(_1: RawForm, _2: &Reg) -> RawForm {"###, 1, [
    ⟨[r###"_9 = const false;"###, r###"_9 = const true;"###], r###"_3 = Reg::kind(copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = discriminant((*_3));"###], r###"switchInt(move _4) -> [0: bb4, 1: bb3, otherwise: bb2];"###⟩,
    ⟨[r###"_5 = discriminant(_1);"###], r###"switchInt(move _5) -> [0: bb6, otherwise: bb5];"###⟩,
    ⟨[r###"_9 = const false;"###, r###"_0 = move _1;"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_0 = RawForm::Empty;"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_9 = const false;"###, r###"_6 = move _1;"###], r###"_7 = Rc::<RawForm>::new(copy _6) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_0 = RawForm::Empty;"###], r###"goto -> bb9;"###⟩,
    ⟨[], r###"_8 = <Reg as Clone>::clone(copy _2) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_0 = RawForm::ThenAll(move _7, move _8);"###], r###"goto -> bb9;"###⟩,
    ⟨[], r###"switchInt(copy _9) -> [0: bb10, otherwise: bb11];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"drop(_1) -> [return: bb10, unwind unreachable];"###⟩]⟩

def pin24065 : Body :=
  ⟨24065, 24097, 24156, r###"fn antimirov::<impl at src/antimirov.rs:200:1: 200:13>::flatten(_1: &RawForm) -> LinearForm {"###, 1, [
    ⟨[], r###"_2 = HashSet::<usize>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = HashSet::<(usize, Reg)>::new() -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = HashSet::<Reg>::new() -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = Reg::eps() -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_6 = &_7;"###, r###"_8 = &mut _2;"###, r###"_9 = &mut _3;"###, r###"_10 = &mut _4;"###], r###"_5 = walk(copy _1, copy _6, copy _8, copy _9, copy _10) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_7) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_13 = move _4;"###], r###"_12 = <HashSet<Reg> as IntoIterator>::into_iter(move _13) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = <std::collections::hash_set::IntoIter<Reg> as Iterator>::collect::<Vec<Reg>>(move _12) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_16 = &mut _11;"###], r###"_15 = <Vec<Reg> as DerefMut>::deref_mut(move _16) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = std::slice::<impl [Reg]>::sort_by::<for<'a, 'b> fn(&'a Reg, &'b Reg) -> std::cmp::Ordering {reg_ord}>(copy _15, reg_ord) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_17 = move _11;"###, r###"_0 = LinearForm(move _17);"###], r###"drop(_3) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_2) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin24158 : Body :=
  ⟨24158, 24172, 24211, r###"fn visit(_1: usize, _2: &Reg, _3: &mut HashSet<usize>, _4: &mut HashSet<(usize, Reg)>) -> bool {"###, 1, [
    ⟨[], r###"_6 = Reg::kind(copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_7 = discriminant((*_6));"###], r###"switchInt(move _7) -> [1: bb3, otherwise: bb2];"###⟩,
    ⟨[r###"_5 = const false;"###], r###"goto -> bb4;"###⟩,
    ⟨[r###"_5 = const true;"###], r###"goto -> bb4;"###⟩,
    ⟨[], r###"switchInt(move _5) -> [0: bb6, otherwise: bb5];"###⟩,
    ⟨[], r###"_0 = HashSet::<usize>::insert(copy _3, copy _1) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"_9 = <Reg as Clone>::clone(copy _2) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_8 = (copy _1, move _9);"###], r###"_0 = HashSet::<(usize, Reg)>::insert(copy _4, move _8) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin24213 : Body :=
  ⟨24213, 24323, 24620, r###"fn walk(_1: &RawForm, _2: &Reg, _3: &mut HashSet<usize>, _4: &mut HashSet<(usize, Reg)>, _5: &mut HashSet<Reg>) -> () {"###, 1, [
    ⟨[r###"_63 = const false;"###, r###"_6 = discriminant((*_1));"###], r###"switchInt(move _6) -> [0: bb59, 1: bb5, 2: bb4, 3: bb3, 4: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_46 = &(((*_1) as ThenAll).0: std::rc::Rc<antimirov::RawForm>);"###, r###"_47 = &(((*_1) as ThenAll).1: residual::Reg);"###], r###"_50 = Reg::kind(copy _2) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[r###"_32 = &(((*_1) as UnionMany).0: std::rc::Rc<std::vec::Vec<antimirov::RawForm>>);"###], r###"_35 = Rc::<Vec<RawForm>>::as_ptr(copy _32) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[r###"_20 = &(((*_1) as Union).0: std::rc::Rc<antimirov::RawForm>);"###, r###"_21 = &(((*_1) as Union).1: std::rc::Rc<antimirov::RawForm>);"###], r###"_24 = Rc::<RawForm>::as_ptr(copy _20) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_7 = &(((*_1) as Leaf).0: residual::Reg);"###], r###"_10 = Reg::kind(copy _2) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_11 = discriminant((*_10));"###], r###"switchInt(move _11) -> [1: bb8, otherwise: bb7];"###⟩,
    ⟨[r###"_9 = const false;"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_9 = const true;"###], r###"goto -> bb9;"###⟩,
    ⟨[], r###"switchInt(move _9) -> [0: bb12, otherwise: bb10];"###⟩,
    ⟨[], r###"_8 = <Reg as Clone>::clone(copy _7) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_63 = const true;"###], r###"goto -> bb16;"###⟩,
    ⟨[], r###"_12 = <Reg as Clone>::clone(copy _7) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[], r###"_13 = <Reg as Clone>::clone(copy _2) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"_8 = Reg::then(move _12, move _13) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_63 = const true;"###], r###"goto -> bb16;"###⟩,
    ⟨[r###"_16 = &_8;"###], r###"_15 = Reg::kind(move _16) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_17 = discriminant((*_15));"###], r###"switchInt(move _17) -> [0: bb19, otherwise: bb18];"###⟩,
    ⟨[r###"_14 = const false;"###], r###"goto -> bb20;"###⟩,
    ⟨[r###"_14 = const true;"###], r###"goto -> bb20;"###⟩,
    ⟨[], r###"switchInt(move _14) -> [0: bb21, otherwise: bb22];"###⟩,
    ⟨[r###"_63 = const false;"###, r###"_19 = move _8;"###], r###"_18 = HashSet::<Reg>::insert(copy _5, move _19) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy _63) -> [0: bb23, otherwise: bb60];"###⟩,
    ⟨[r###"_63 = const false;"###], r###"goto -> bb59;"###⟩,
    ⟨[r###"_23 = move _24 as usize (PointerExposeProvenance);"###], r###"_22 = visit(move _23, copy _2, copy _3, copy _4) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _22) -> [0: bb28, otherwise: bb26];"###⟩,
    ⟨[], r###"_26 = <Rc<RawForm> as Deref>::deref(copy _20) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[], r###"_25 = walk(copy _26, copy _2, copy _3, copy _4, copy _5) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[], r###"_29 = Rc::<RawForm>::as_ptr(copy _21) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[r###"_28 = move _29 as usize (PointerExposeProvenance);"###], r###"_27 = visit(move _28, copy _2, copy _3, copy _4) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _27) -> [0: bb59, otherwise: bb31];"###⟩,
    ⟨[], r###"_31 = <Rc<RawForm> as Deref>::deref(copy _21) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[], r###"_30 = walk(copy _31, copy _2, copy _3, copy _4, copy _5) -> [return: bb59, unwind unreachable];"###⟩,
    ⟨[r###"_34 = move _35 as usize (PointerExposeProvenance);"###], r###"_33 = visit(move _34, copy _2, copy _3, copy _4) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _33) -> [0: bb59, otherwise: bb35];"###⟩,
    ⟨[], r###"_39 = <Rc<Vec<RawForm>> as Deref>::deref(copy _32) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[], r###"_38 = <Vec<RawForm> as Deref>::deref(copy _39) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[], r###"_37 = core::slice::<impl [RawForm]>::iter(copy _38) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨[], r###"_36 = <std::slice::Iter<'_, RawForm> as IntoIterator>::into_iter(move _37) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨[r###"_40 = move _36;"###], r###"goto -> bb40;"###⟩,
    ⟨[r###"_42 = &mut _40;"###], r###"_41 = <std::slice::Iter<'_, RawForm> as Iterator>::next(copy _42) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[r###"_43 = discriminant(_41);"###], r###"switchInt(move _43) -> [0: bb59, 1: bb42, otherwise: bb1];"###⟩,
    ⟨[r###"_44 = copy ((_41 as Some).0: &antimirov::RawForm);"###], r###"_45 = walk(copy _44, copy _2, copy _3, copy _4, copy _5) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[r###"_51 = discriminant((*_50));"###], r###"switchInt(move _51) -> [1: bb45, otherwise: bb44];"###⟩,
    ⟨[r###"_49 = const false;"###], r###"goto -> bb46;"###⟩,
    ⟨[r###"_49 = const true;"###], r###"goto -> bb46;"###⟩,
    ⟨[], r###"switchInt(move _49) -> [0: bb48, otherwise: bb47];"###⟩,
    ⟨[], r###"_48 = <Reg as Clone>::clone(copy _47) -> [return: bb53, unwind unreachable];"###⟩,
    ⟨[], r###"_53 = Box::<[Reg; 2]>::new_uninit() -> [return: bb49, unwind unreachable];"###⟩,
    ⟨[], r###"_54 = <Reg as Clone>::clone(copy _47) -> [return: bb50, unwind unreachable];"###⟩,
    ⟨[], r###"_55 = <Reg as Clone>::clone(copy _2) -> [return: bb51, unwind unreachable];"###⟩,
    ⟨[r###"_64 = copy (_53.0: std::ptr::Unique<std::mem::MaybeUninit<[residual::Reg; 2]>>) as *const std::mem::MaybeUninit<[residual::Reg; 2]> (BoxDerefTransmute);"###, r###"_65 = copy _64 as *const () (PtrToPtr);"###, r###"_66 = copy _65 as usize (Transmute);"###, r###"_67 = Sub(const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_68 = BitAnd(copy _66, copy _67);"###, r###"_69 = Eq(copy _68, const 0_usize);"###], r###"assert(copy _69, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::ALIGN, copy _66) -> [success: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_48 = Reg::concat(move _52) -> [return: bb53, unwind unreachable];"###⟩,
    ⟨[], r###"_58 = Rc::<RawForm>::as_ptr(copy _46) -> [return: bb54, unwind unreachable];"###⟩,
    ⟨[r###"_57 = move _58 as usize (PointerExposeProvenance);"###, r###"_59 = &_48;"###], r###"_56 = visit(move _57, copy _59, copy _3, copy _4) -> [return: bb55, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _56) -> [0: bb58, otherwise: bb56];"###⟩,
    ⟨[], r###"_61 = <Rc<RawForm> as Deref>::deref(copy _46) -> [return: bb57, unwind unreachable];"###⟩,
    ⟨[r###"_62 = &_48;"###], r###"_60 = walk(copy _61, copy _62, copy _3, copy _4, copy _5) -> [return: bb58, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_48) -> [return: bb59, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"drop(_8) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_70 = copy _64 as *const () (PtrToPtr);"###, r###"_71 = copy _70 as usize (Transmute);"###, r###"_72 = Ne(const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);"###, r###"_73 = Eq(copy _71, const 0_usize);"###, r###"_74 = BitAnd(copy _73, copy _72);"###, r###"_75 = Not(copy _74);"###], r###"assert(copy _75, "null pointer dereference occurred") -> [success: bb62, unwind unreachable];"###⟩,
    ⟨[r###"(((*_64).1: std::mem::ManuallyDrop<[residual::Reg; 2]>).0: [residual::Reg; 2]) = [move _54, move _55];"###], r###"_52 = std::boxed::box_assume_init_into_vec_unsafe::<Reg, 2>(copy _53) -> [return: bb52, unwind unreachable];"###⟩]⟩

def pin24622 : Body :=
  ⟨24622, 24699, 24904, r###"fn partial_der(_1: &Reg, _2: char, _3: &mut HashMap<(Reg, char), RawForm>) -> RawForm {"###, 1, [
    ⟨[r###"_5 = &(*_3);"###], r###"_8 = <Reg as Clone>::clone(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_7 = (move _8, copy _2);"###, r###"_6 = &_7;"###], r###"_4 = HashMap::<(Reg, char), RawForm>::get::<(Reg, char)>(move _5, copy _6) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_9 = discriminant(_4);"###], r###"switchInt(move _9) -> [1: bb3, 0: bb5, otherwise: bb8];"###⟩,
    ⟨[r###"_10 = copy ((_4 as Some).0: &antimirov::RawForm);"###], r###"_0 = <RawForm as Clone>::clone(copy _10) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_7) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_7) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_12 = Reg::kind(copy _1) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_13 = discriminant((*_12));"###], r###"switchInt(move _13) -> [0: bb13, 1: bb13, 2: bb12, 3: bb10, 4: bb11, 5: bb9, otherwise: bb8];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_41 = &(((*_12) as Star).0: residual::Reg);"###], r###"_42 = partial_der(copy _41, copy _2, copy _3) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨[r###"_24 = &(((*_12) as Concat).0: std::vec::Vec<residual::Reg>);"###], r###"_25 = Vec::<Reg>::is_empty(copy _24) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[r###"_17 = &(((*_12) as Alt).0: std::vec::Vec<residual::Reg>);"###], r###"_21 = <Vec<Reg> as Deref>::deref(copy _17) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_14 = &(((*_12) as Atom).0: charset::CharSet);"###], r###"_15 = CharSet::contains(copy _14, copy _2) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = RawForm::empty() -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _15) -> [0: bb17, otherwise: bb15];"###⟩,
    ⟨[], r###"_16 = Reg::eps() -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = RawForm::singleton(move _16) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = RawForm::empty() -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[], r###"_20 = core::slice::<impl [Reg]>::iter(copy _21) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_23 = &_2;"###, r###"_22 = {closure@src/antimirov.rs:465:53: 465:56} { ch: move _23, cache: copy _3 };"###], r###"_19 = <std::slice::Iter<'_, Reg> as Iterator>::map::<RawForm, {closure@src/antimirov.rs:465:53: 465:56}>(move _20, move _22) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[], r###"_18 = <std::iter::Map<std::slice::Iter<'_, Reg>, {closure@src/antimirov.rs:465:53: 465:56}> as Iterator>::collect::<Vec<RawForm>>(move _19) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = RawForm::union_many(move _18) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _25) -> [0: bb24, otherwise: bb23];"###⟩,
    ⟨[], r###"_11 = RawForm::empty() -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[], r###"_26 = <Vec<Reg> as std::ops::Index<usize>>::index(copy _24, const 0_usize) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"_29 = Vec::<Reg>::len(copy _24) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[r###"_28 = Eq(move _29, const 1_usize);"###], r###"switchInt(move _28) -> [0: bb28, otherwise: bb27];"###⟩,
    ⟨[], r###"_27 = Reg::eps() -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[r###"_32 = std::ops::RangeFrom::<usize> { start: const 1_usize };"###], r###"_31 = <Vec<Reg> as std::ops::Index<std::ops::RangeFrom<usize>>>::index(copy _24, move _32) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[], r###"_30 = std::slice::<impl [Reg]>::to_vec(copy _31) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[], r###"_27 = Reg::concat(move _30) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"_34 = partial_der(copy _26, copy _2, copy _3) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[r###"_35 = &_27;"###], r###"_33 = RawForm::then_all(move _34, copy _35) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[], r###"_36 = Reg::nullable(copy _26) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _36) -> [0: bb38, otherwise: bb35];"###⟩,
    ⟨[r###"_38 = move _33;"###, r###"_40 = &_27;"###], r###"_39 = partial_der(copy _40, copy _2, copy _3) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[], r###"_37 = RawForm::union(move _38, move _39) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[r###"_33 = move _37;"###], r###"goto -> bb38;"###⟩,
    ⟨[r###"_11 = move _33;"###], r###"drop(_27) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = RawForm::then_all(move _42, copy _1) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[], r###"_45 = <Reg as Clone>::clone(copy _1) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[r###"_44 = (move _45, copy _2);"###, r###"_47 = &_11;"###], r###"_46 = <RawForm as Clone>::clone(move _47) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨[], r###"_43 = HashMap::<(Reg, char), RawForm>::insert(copy _3, move _44, move _46) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_43) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨[r###"_0 = move _11;"###], r###"goto -> bb45;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin24906 : Body :=
  ⟨24906, 24915, 24925, r###"fn partial_der::{closure#0}(_1: &mut {closure@src/antimirov.rs:465:53: 465:56}, _2: &Reg) -> RawForm {"###, 1, [
    ⟨[r###"_4 = no_retag copy ((*_1).0: &char);"###, r###"_3 = copy (*_4);"###, r###"_5 = no_retag copy ((*_1).1: &mut std::collections::HashMap<(residual::Reg, char), antimirov::RawForm>);"###], r###"_0 = partial_der(copy _2, move _3, copy _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin24927 : Body :=
  ⟨24927, 24942, 24977, r###"fn partial_der_form(_1: &LinearForm, _2: char, _3: &mut HashMap<(Reg, char), RawForm>) -> LinearForm {"###, 1, [
    ⟨[r###"_10 = &((*_1).0: std::vec::Vec<residual::Reg>);"###], r###"_9 = <Vec<Reg> as Deref>::deref(move _10) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_8 = core::slice::<impl [Reg]>::iter(copy _9) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_12 = &_2;"###, r###"_11 = {closure@src/antimirov.rs:499:43: 499:46} { ch: move _12, cache: copy _3 };"###], r###"_7 = <std::slice::Iter<'_, Reg> as Iterator>::map::<RawForm, {closure@src/antimirov.rs:499:43: 499:46}>(move _8, move _11) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_6 = <std::iter::Map<std::slice::Iter<'_, Reg>, {closure@src/antimirov.rs:499:43: 499:46}> as Iterator>::collect::<Vec<RawForm>>(move _7) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = RawForm::union_many(move _6) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_4 = &_5;"###], r###"_0 = RawForm::flatten(move _4) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_5) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin24979 : Body :=
  ⟨24979, 24988, 24998, r###"fn partial_der_form::{closure#0}(_1: &mut {closure@src/antimirov.rs:499:43: 499:46}, _2: &Reg) -> RawForm {"###, 1, [
    ⟨[r###"_4 = no_retag copy ((*_1).0: &char);"###, r###"_3 = copy (*_4);"###, r###"_5 = no_retag copy ((*_1).1: &mut std::collections::HashMap<(residual::Reg, char), antimirov::RawForm>);"###], r###"_0 = partial_der(copy _2, move _3, copy _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin26962 : Body :=
  ⟨26962, 26966, 26970, r###"fn antimirov::<impl at src/antimirov.rs:783:1: 783:42>::name(_1: &AntimirovBackend) -> &str {"###, 1, [
    ⟨[r###"_0 = const "antimirov";"###], r###"return;"###⟩]⟩

def pin26976 : Body :=
  ⟨26976, 26980, 26984, r###"fn antimirov::<impl at src/antimirov.rs:783:1: 783:42>::version(_1: &AntimirovBackend) -> &str {"###, 1, [
    ⟨[r###"_0 = const "1";"###], r###"return;"###⟩]⟩

def pin27078 : Body :=
  ⟨27078, 27086, 27093, r###"fn antimirov::<impl at src/antimirov.rs:783:1: 783:42>::match_input(_1: &AntimirovBackend, _2: &Expr, _3: &Nfa, _4: &str, _5: &Config) -> BackendResult {"###, 1, [
    ⟨[], r###"_0 = match_antimirov(copy _2, copy _4, copy _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin27095 : Body :=
  ⟨27095, 27122, 27170, r###"fn antimirov::<impl at src/antimirov.rs:880:1: 880:24>::new(_1: LinearForm) -> LinearFormInterner {"###, 1, [
    ⟨[], r###"_2 = HashMap::<LinearForm, usize>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = &mut _2;"###, r###"_6 = &_1;"###], r###"_5 = <LinearForm as Clone>::clone(move _6) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = HashMap::<LinearForm, usize>::insert(move _4, move _5, const 0_usize) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_7 = move _2;"###], r###"_9 = Box::<[LinearForm; 1]>::new_uninit() -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_10 = copy (_9.0: std::ptr::Unique<std::mem::MaybeUninit<[antimirov::LinearForm; 1]>>) as *const std::mem::MaybeUninit<[antimirov::LinearForm; 1]> (BoxDerefTransmute);"###, r###"_11 = copy _10 as *const () (PtrToPtr);"###, r###"_12 = copy _11 as usize (Transmute);"###, r###"_13 = Sub(const <std::mem::MaybeUninit<[antimirov::LinearForm; 1]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_14 = BitAnd(copy _12, copy _13);"###, r###"_15 = Eq(copy _14, const 0_usize);"###], r###"assert(copy _15, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[antimirov::LinearForm; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _12) -> [success: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_0 = LinearFormInterner { ids: move _7, states: move _8 };"###], r###"return;"###⟩,
    ⟨[r###"_16 = copy _10 as *const () (PtrToPtr);"###, r###"_17 = copy _16 as usize (Transmute);"###, r###"_18 = Ne(const <std::mem::MaybeUninit<[antimirov::LinearForm; 1]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);"###, r###"_19 = Eq(copy _17, const 0_usize);"###, r###"_20 = BitAnd(copy _19, copy _18);"###, r###"_21 = Not(copy _20);"###], r###"assert(copy _21, "null pointer dereference occurred") -> [success: bb7, unwind unreachable];"###⟩,
    ⟨[r###"(((*_10).1: std::mem::ManuallyDrop<[antimirov::LinearForm; 1]>).0: [antimirov::LinearForm; 1]) = [copy _1];"###], r###"_8 = std::boxed::box_assume_init_into_vec_unsafe::<LinearForm, 1>(copy _9) -> [return: bb5, unwind unreachable];"###⟩]⟩

def pin27172 : Body :=
  ⟨27172, 27202, 27272, r###"fn antimirov::<impl at src/antimirov.rs:880:1: 880:24>::intern(_1: &mut LinearFormInterner, _2: LinearForm, _3: usize) -> std::option::Option<usize> {"###, 1, [
    ⟨[r###"_5 = &((*_1).0: std::collections::HashMap<antimirov::LinearForm, usize>);"###, r###"_6 = &_2;"###], r###"_4 = HashMap::<LinearForm, usize>::get::<LinearForm>(move _5, copy _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_7 = discriminant(_4);"###], r###"switchInt(move _7) -> [1: bb2, 0: bb3, otherwise: bb13];"###⟩,
    ⟨[r###"_21 = no_retag copy ((_4 as Some).0: &usize);"###, r###"_8 = copy (*_21);"###, r###"_0 = std::option::Option::<usize>::Some(copy _8);"###], r###"goto -> bb11;"###⟩,
    ⟨[r###"_11 = &((*_1).1: std::vec::Vec<antimirov::LinearForm>);"###], r###"_10 = Vec::<LinearForm>::len(move _11) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_9 = Ge(move _10, copy _3);"###], r###"switchInt(move _9) -> [0: bb6, otherwise: bb5];"###⟩,
    ⟨[r###"_0 = std::option::Option::<usize>::None;"###], r###"goto -> bb11;"###⟩,
    ⟨[r###"_13 = &((*_1).1: std::vec::Vec<antimirov::LinearForm>);"###], r###"_12 = Vec::<LinearForm>::len(move _13) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_15 = &mut ((*_1).1: std::vec::Vec<antimirov::LinearForm>);"###, r###"_17 = &_2;"###], r###"_16 = <LinearForm as Clone>::clone(move _17) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = Vec::<LinearForm>::push(move _15, move _16) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_19 = &mut ((*_1).0: std::collections::HashMap<antimirov::LinearForm, usize>);"###, r###"_20 = move _2;"###], r###"_18 = HashMap::<LinearForm, usize>::insert(move _19, move _20, copy _12) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_0 = std::option::Option::<usize>::Some(copy _12);"###], r###"goto -> bb12;"###⟩,
    ⟨[], r###"drop(_2) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"unreachable;"###⟩]⟩

def pin27274 : Body :=
  ⟨27274, 27419, 27706, r###"fn match_antimirov(_1: &Expr, _2: &str, _3: &Config) -> BackendResult {"###, 1, [
    ⟨[], r###"_4 = Instant::now() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_6 = copy ((*_3).2: u64);"###], r###"_5 = Duration::from_millis(move _6) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_9 = from_expr(copy _1) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_8 = LinearForm::singleton(move _9) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = LinearFormInterner::new(move _8) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"_10 = HashMap::<(Reg, char), RawForm>::new() -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = HashMap::<(usize, char), usize>::new() -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_12 = const 0_usize;"###, r###"_13 = const 0_usize;"###], r###"_15 = core::str::<impl str>::chars(copy _2) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = <Chars<'_> as IntoIterator>::into_iter(move _15) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_16 = move _14;"###], r###"goto -> bb10;"###⟩,
    ⟨[r###"_18 = &mut _16;"###], r###"_17 = <Chars<'_> as Iterator>::next(copy _18) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_19 = discriminant(_17);"###], r###"switchInt(move _19) -> [0: bb37, 1: bb13, otherwise: bb12];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_20 = copy ((_17 as Some).0: char);"###, r###"_24 = &_4;"###], r###"_23 = Instant::elapsed(move _24) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_22 = &_23;"###, r###"_25 = &_5;"###], r###"_21 = <Duration as PartialOrd>::ge(move _22, move _25) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _21) -> [0: bb20, otherwise: bb16];"###⟩,
    ⟨[r###"_26 = BackendStatus::Timeout;"###, r###"_27 = std::option::Option::<std::string::String>::None;"###, r###"_28 = std::option::Option::<std::string::String>::None;"###, r###"_30 = &(_7.1: std::vec::Vec<antimirov::LinearForm>);"###], r###"_29 = Vec::<LinearForm>::len(move _30) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_31 = copy _13;"###, r###"_35 = &_4;"###], r###"_34 = Instant::elapsed(move _35) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_33 = &_34;"###], r###"_32 = Duration::as_millis(move _33) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_0 = BackendResult { status: move _26, witness: move _27, relation: move _28, visited_states: move _29, generated_transitions: move _31, analysis_ms: move _32, witness_extraction_ms: const 0_u128 };"###], r###"goto -> bb51;"###⟩,
    ⟨[r###"_36 = AddWithOverflow(copy _13, const 1_usize);"###], r###"assert(!move (_36.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _13, const 1_usize) -> [success: bb21, unwind unreachable];"###⟩,
    ⟨[r###"_13 = move (_36.0: usize);"###, r###"_39 = &_11;"###, r###"_42 = copy _12;"###, r###"_41 = (move _42, copy _20);"###, r###"_40 = &_41;"###], r###"_38 = HashMap::<(usize, char), usize>::get::<(usize, char)>(move _39, copy _40) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[r###"_43 = discriminant(_38);"###], r###"switchInt(move _43) -> [0: bb23, 1: bb24, otherwise: bb12];"###⟩,
    ⟨[r###"_47 = &(_7.1: std::vec::Vec<antimirov::LinearForm>);"###, r###"_48 = copy _12;"###], r###"_46 = <Vec<LinearForm> as std::ops::Index<usize>>::index(move _47, move _48) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_97 = no_retag copy ((_38 as Some).0: &usize);"###, r###"_44 = copy (*_97);"###, r###"_37 = copy _44;"###], r###"goto -> bb34;"###⟩,
    ⟨[r###"_49 = &mut _10;"###], r###"_45 = partial_der_form(copy _46, copy _20, copy _49) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[r###"_51 = &mut _7;"###, r###"_52 = copy ((*_3).1: usize);"###], r###"_50 = LinearFormInterner::intern(move _51, copy _45, move _52) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[r###"_53 = discriminant(_50);"###], r###"switchInt(move _53) -> [0: bb28, 1: bb29, otherwise: bb12];"###⟩,
    ⟨[r###"_59 = BackendStatus::StateLimit;"###, r###"_60 = std::option::Option::<std::string::String>::None;"###, r###"_61 = std::option::Option::<std::string::String>::None;"###, r###"_63 = &(_7.1: std::vec::Vec<antimirov::LinearForm>);"###], r###"_62 = Vec::<LinearForm>::len(move _63) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[r###"_54 = copy ((_50 as Some).0: usize);"###, r###"_56 = &mut _11;"###, r###"_58 = copy _12;"###, r###"_57 = (move _58, copy _20);"###], r###"_55 = HashMap::<(usize, char), usize>::insert(move _56, move _57, copy _54) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[r###"_37 = copy _54;"###], r###"goto -> bb34;"###⟩,
    ⟨[r###"_64 = copy _13;"###, r###"_68 = &_4;"###], r###"_67 = Instant::elapsed(move _68) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[r###"_66 = &_67;"###], r###"_65 = Duration::as_millis(move _66) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[r###"_0 = BackendResult { status: move _59, witness: move _60, relation: move _61, visited_states: move _62, generated_transitions: move _64, analysis_ms: move _65, witness_extraction_ms: const 0_u128 };"###], r###"goto -> bb51;"###⟩,
    ⟨[r###"_69 = copy _37;"###, r###"_12 = move _69;"###, r###"_72 = &(_7.1: std::vec::Vec<antimirov::LinearForm>);"###, r###"_73 = copy _12;"###], r###"_71 = <Vec<LinearForm> as std::ops::Index<usize>>::index(move _72, move _73) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨[], r###"_70 = LinearForm::is_empty(copy _71) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _70) -> [0: bb10, otherwise: bb37];"###⟩,
    ⟨[r###"_77 = &_4;"###], r###"_76 = Instant::elapsed(move _77) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨[r###"_75 = &_76;"###], r###"_74 = Duration::as_millis(move _75) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨[r###"_79 = &(_7.1: std::vec::Vec<antimirov::LinearForm>);"###, r###"_80 = copy _12;"###], r###"_78 = <Vec<LinearForm> as std::ops::Index<usize>>::index(move _79, move _80) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[], r###"_81 = LinearForm::nullable(copy _78) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _81) -> [0: bb46, otherwise: bb42];"###⟩,
    ⟨[r###"_82 = BackendStatus::Found;"###], r###"_84 = <str as ToOwned>::to_owned(copy _2) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[r###"_83 = std::option::Option::<std::string::String>::Some(move _84);"###, r###"_87 = const report::relation::IN_LANGUAGE;"###], r###"_86 = <str as ToOwned>::to_owned(move _87) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨[r###"_85 = std::option::Option::<std::string::String>::Some(move _86);"###, r###"_89 = &(_7.1: std::vec::Vec<antimirov::LinearForm>);"###], r###"_88 = Vec::<LinearForm>::len(move _89) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[r###"_90 = copy _13;"###, r###"_0 = BackendResult { status: move _82, witness: move _83, relation: move _85, visited_states: move _88, generated_transitions: move _90, analysis_ms: copy _74, witness_extraction_ms: const 0_u128 };"###], r###"goto -> bb48;"###⟩,
    ⟨[r###"_91 = BackendStatus::Exhausted;"###, r###"_92 = std::option::Option::<std::string::String>::None;"###, r###"_93 = std::option::Option::<std::string::String>::None;"###, r###"_95 = &(_7.1: std::vec::Vec<antimirov::LinearForm>);"###], r###"_94 = Vec::<LinearForm>::len(move _95) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨[r###"_96 = copy _13;"###, r###"_0 = BackendResult { status: move _91, witness: move _92, relation: move _93, visited_states: move _94, generated_transitions: move _96, analysis_ms: copy _74, witness_extraction_ms: const 0_u128 };"###], r###"goto -> bb48;"###⟩,
    ⟨[], r###"drop(_11) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_10) -> [return: bb50, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_7) -> [return: bb54, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_11) -> [return: bb52, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_10) -> [return: bb53, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_7) -> [return: bb54, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin28014 : Body :=
  ⟨28014, 28022, 28036, r###"fn ast::<impl at src/ast.rs:23:10: 23:15>::clone(_1: &Expr) -> Expr {"###, 1, [
    ⟨[r###"_3 = &((*_1).0: ast::ExprKind);"###], r###"_2 = <ExprKind as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_5 = &((*_1).1: ast::Span);"###], r###"_4 = <Span as Clone>::clone(copy _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Expr { kind: move _2, span: move _4 };"###], r###"return;"###⟩]⟩

def pin28116 : Body :=
  ⟨28116, 28180, 28315, r###"fn ast::<impl at src/ast.rs:34:1: 34:10>::reversed(_1: &Expr) -> Expr {"###, 1, [
    ⟨[r###"_3 = &((*_1).0: ast::ExprKind);"###, r###"_4 = discriminant((*_3));"###], r###"switchInt(move _4) -> [0: bb9, 1: bb8, 2: bb7, 3: bb6, 4: bb5, 5: bb4, 6: bb3, 7: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_2 = ExprKind::AnchorStart;"###], r###"goto -> bb22;"###⟩,
    ⟨[r###"_2 = ExprKind::AnchorEnd;"###], r###"goto -> bb22;"###⟩,
    ⟨[r###"_20 = &(((*_3) as Repeat).0: std::boxed::Box<ast::Expr>);"###, r###"_21 = &(((*_3) as Repeat).1: usize);"###, r###"_22 = &(((*_3) as Repeat).2: std::option::Option<usize>);"###, r###"_30 = no_retag copy (*_20);"###, r###"_31 = copy (_30.0: std::ptr::Unique<ast::Expr>) as *const ast::Expr (BoxDerefTransmute);"###, r###"_32 = copy _31 as *const () (PtrToPtr);"###, r###"_33 = copy _32 as usize (Transmute);"###, r###"_34 = Sub(const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_35 = BitAnd(copy _33, copy _34);"###, r###"_36 = Eq(copy _35, const 0_usize);"###], r###"assert(copy _36, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, copy _33) -> [success: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_15 = &(((*_3) as Alt).0: std::vec::Vec<ast::Expr>);"###], r###"_19 = <Vec<Expr> as Deref>::deref(copy _15) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_9 = &(((*_3) as Concat).0: std::vec::Vec<ast::Expr>);"###], r###"_14 = <Vec<Expr> as Deref>::deref(copy _9) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_7 = &(((*_3) as CharSet).0: charset::CharSet);"###], r###"_8 = <CharSet as Clone>::clone(copy _7) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_5 = &(((*_3) as Literal).0: char);"###, r###"_6 = copy (*_5);"###, r###"_2 = ExprKind::Literal(move _6);"###], r###"goto -> bb22;"###⟩,
    ⟨[r###"_2 = ExprKind::Empty;"###], r###"goto -> bb22;"###⟩,
    ⟨[r###"_2 = ExprKind::CharSet(move _8);"###], r###"goto -> bb22;"###⟩,
    ⟨[], r###"_13 = core::slice::<impl [Expr]>::iter(copy _14) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"_12 = <std::slice::Iter<'_, Expr> as Iterator>::rev(move _13) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = <Rev<std::slice::Iter<'_, Expr>> as Iterator>::map::<Expr, for<'a> fn(&'a Expr) -> Expr {Expr::reversed}>(move _12, Expr::reversed) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"_10 = <std::iter::Map<Rev<std::slice::Iter<'_, Expr>>, for<'a> fn(&'a Expr) -> Expr {Expr::reversed}> as Iterator>::collect::<Vec<Expr>>(move _11) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_2 = ExprKind::Concat(move _10);"###], r###"goto -> bb22;"###⟩,
    ⟨[], r###"_18 = core::slice::<impl [Expr]>::iter(copy _19) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[], r###"_17 = <std::slice::Iter<'_, Expr> as Iterator>::map::<Expr, for<'a> fn(&'a Expr) -> Expr {Expr::reversed}>(move _18, Expr::reversed) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[], r###"_16 = <std::iter::Map<std::slice::Iter<'_, Expr>, for<'a> fn(&'a Expr) -> Expr {Expr::reversed}> as Iterator>::collect::<Vec<Expr>>(move _17) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_2 = ExprKind::Alt(move _16);"###], r###"goto -> bb22;"###⟩,
    ⟨[], r###"_23 = Box::<Expr>::new(move _24) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[r###"_26 = copy (*_21);"###, r###"_27 = copy (*_22);"###, r###"_2 = ExprKind::Repeat { expr: move _23, min: move _26, max: move _27 };"###], r###"goto -> bb22;"###⟩,
    ⟨[r###"_28 = move _2;"###, r###"_29 = copy ((*_1).1: ast::Span);"###, r###"_0 = Expr { kind: move _28, span: move _29 };"###], r###"return;"###⟩,
    ⟨[r###"_37 = copy _31 as *const () (PtrToPtr);"###, r###"_38 = copy _37 as usize (Transmute);"###, r###"_39 = Eq(copy _38, const 0_usize);"###, r###"_40 = BitAnd(copy _39, const true);"###, r###"_41 = Not(copy _40);"###], r###"assert(copy _41, "null reference produced") -> [success: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_25 = &(*_31);"###], r###"_24 = Expr::reversed(move _25) -> [return: bb20, unwind unreachable];"###⟩]⟩

def pin28328 : Body :=
  ⟨28328, 28364, 28445, r###"fn ast::<impl at src/ast.rs:71:10: 71:15>::clone(_1: &ExprKind) -> ExprKind {"###, 1, [
    ⟨[r###"_2 = discriminant((*_1));"###], r###"switchInt(move _2) -> [0: bb9, 1: bb8, 2: bb7, 3: bb6, 4: bb5, 5: bb4, 6: bb3, 7: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_0 = ExprKind::AnchorEnd;"###], r###"goto -> bb15;"###⟩,
    ⟨[r###"_0 = ExprKind::AnchorStart;"###], r###"goto -> bb15;"###⟩,
    ⟨[r###"_11 = &(((*_1) as Repeat).0: std::boxed::Box<ast::Expr>);"###, r###"_12 = &(((*_1) as Repeat).1: usize);"###, r###"_13 = &(((*_1) as Repeat).2: std::option::Option<usize>);"###], r###"_14 = <Box<Expr> as Clone>::clone(copy _11) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_9 = &(((*_1) as Alt).0: std::vec::Vec<ast::Expr>);"###], r###"_10 = <Vec<Expr> as Clone>::clone(copy _9) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_7 = &(((*_1) as Concat).0: std::vec::Vec<ast::Expr>);"###], r###"_8 = <Vec<Expr> as Clone>::clone(copy _7) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_5 = &(((*_1) as CharSet).0: charset::CharSet);"###], r###"_6 = <CharSet as Clone>::clone(copy _5) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_3 = &(((*_1) as Literal).0: char);"###, r###"_4 = copy (*_3);"###, r###"_0 = ExprKind::Literal(move _4);"###], r###"goto -> bb15;"###⟩,
    ⟨[r###"_0 = ExprKind::Empty;"###], r###"goto -> bb15;"###⟩,
    ⟨[r###"_0 = ExprKind::CharSet(move _6);"###], r###"goto -> bb15;"###⟩,
    ⟨[r###"_0 = ExprKind::Concat(move _8);"###], r###"goto -> bb15;"###⟩,
    ⟨[r###"_0 = ExprKind::Alt(move _10);"###], r###"goto -> bb15;"###⟩,
    ⟨[r###"_15 = copy (*_12);"###], r###"_16 = <std::option::Option<usize> as Clone>::clone(copy _13) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_0 = ExprKind::Repeat { expr: move _14, min: move _15, max: move _16 };"###], r###"goto -> bb15;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin28916 : Body :=
  ⟨28916, 28926, 28948, r###"fn charset::<impl at src/charset.rs:4:34: 4:43>::eq(_1: &Interval, _2: &Interval) -> bool {"###, 1, [
    ⟨[r###"_4 = copy ((*_1).0: u32);"###, r###"_5 = copy ((*_2).0: u32);"###, r###"_3 = Eq(move _4, move _5);"###], r###"switchInt(move _3) -> [0: bb2, otherwise: bb1];"###⟩,
    ⟨[r###"_6 = copy ((*_1).1: u32);"###, r###"_7 = copy ((*_2).1: u32);"###, r###"_0 = Eq(move _6, move _7);"###], r###"goto -> bb3;"###⟩,
    ⟨[r###"_0 = const false;"###], r###"goto -> bb3;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin28950 : Body :=
  ⟨28950, 28958, 28971, r###"fn charset::<impl at src/charset.rs:4:45: 4:49>::hash(_1: &Interval, _2: &mut __H) -> () {"###, 1, [
    ⟨[r###"_4 = &((*_1).0: u32);"###], r###"_3 = <u32 as Hash>::hash::<__H>(copy _4, copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_5 = &((*_1).1: u32);"###], r###"_0 = <u32 as Hash>::hash::<__H>(copy _5, copy _2) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin29254 : Body :=
  ⟨29254, 29261, 29270, r###"fn charset::<impl at src/charset.rs:21:28: 21:37>::eq(_1: &CharSet, _2: &CharSet) -> bool {"###, 1, [
    ⟨[r###"_3 = &((*_1).0: std::vec::Vec<charset::Interval>);"###, r###"_4 = &((*_2).0: std::vec::Vec<charset::Interval>);"###], r###"_0 = <Vec<Interval> as PartialEq>::eq(move _3, move _4) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin29272 : Body :=
  ⟨29272, 29278, 29286, r###"fn charset::<impl at src/charset.rs:21:39: 21:43>::hash(_1: &CharSet, _2: &mut __H) -> () {"###, 1, [
    ⟨[r###"_3 = &((*_1).0: std::vec::Vec<charset::Interval>);"###], r###"_0 = <Vec<Interval> as Hash>::hash::<__H>(copy _3, copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin36294 : Body :=
  ⟨36294, 36414, 36700, r###"fn derivative::<impl at src/derivative.rs:30:1: 30:9>::derivative(_1: &Reg, _2: char, _3: &mut HashMap<(Reg, char), Reg>) -> Reg {"###, 1, [
    ⟨[], r###"_5 = <Reg as Clone>::clone(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = (move _5, copy _2);"###, r###"_7 = &(*_3);"###, r###"_8 = &_4;"###], r###"_6 = HashMap::<(Reg, char), Reg>::get::<(Reg, char)>(move _7, copy _8) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_9 = discriminant(_6);"###], r###"switchInt(move _9) -> [1: bb3, 0: bb5, otherwise: bb7];"###⟩,
    ⟨[r###"_10 = copy ((_6 as Some).0: &residual::Reg);"###], r###"_0 = <Reg as Clone>::clone(copy _10) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_4) -> [return: bb50, unwind unreachable];"###⟩,
    ⟨[], r###"_12 = Reg::kind(copy _1) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_13 = discriminant((*_12));"###], r###"switchInt(move _13) -> [0: bb12, 1: bb12, 2: bb11, 3: bb10, 4: bb9, 5: bb8, otherwise: bb7];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_43 = &(((*_12) as Star).0: residual::Reg);"###], r###"_45 = Box::<[Reg; 2]>::new_uninit() -> [return: bb42, unwind unreachable];"###⟩,
    ⟨[r###"_36 = &(((*_12) as Alt).0: std::vec::Vec<residual::Reg>);"###], r###"_40 = <Vec<Reg> as Deref>::deref(copy _36) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨[r###"_16 = &(((*_12) as Concat).0: std::vec::Vec<residual::Reg>);"###], r###"_17 = Vec::<Reg>::is_empty(copy _16) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_14 = &(((*_12) as Atom).0: charset::CharSet);"###], r###"_15 = CharSet::contains(copy _14, copy _2) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = Reg::null() -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _15) -> [0: bb15, otherwise: bb14];"###⟩,
    ⟨[], r###"_11 = Reg::eps() -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = Reg::null() -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _17) -> [0: bb18, otherwise: bb17];"###⟩,
    ⟨[], r###"_11 = Reg::null() -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"_18 = <Vec<Reg> as std::ops::Index<usize>>::index(copy _16, const 0_usize) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[], r###"_21 = Vec::<Reg>::len(copy _16) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_20 = Eq(move _21, const 1_usize);"###], r###"switchInt(move _20) -> [0: bb22, otherwise: bb21];"###⟩,
    ⟨[], r###"_19 = Reg::eps() -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_24 = std::ops::RangeFrom::<usize> { start: const 1_usize };"###], r###"_23 = <Vec<Reg> as std::ops::Index<std::ops::RangeFrom<usize>>>::index(copy _16, move _24) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[], r###"_22 = std::slice::<impl [Reg]>::to_vec(copy _23) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[], r###"_19 = Reg::concat(move _22) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"_27 = Box::<[Reg; 2]>::new_uninit() -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[], r###"_28 = derivative::<impl Reg>::derivative(copy _18, copy _2, copy _3) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[r###"_30 = &_19;"###], r###"_29 = <Reg as Clone>::clone(move _30) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_52 = copy (_27.0: std::ptr::Unique<std::mem::MaybeUninit<[residual::Reg; 2]>>) as *const std::mem::MaybeUninit<[residual::Reg; 2]> (BoxDerefTransmute);"###, r###"_65 = copy _52 as *const () (PtrToPtr);"###, r###"_66 = copy _65 as usize (Transmute);"###, r###"_67 = Sub(const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_68 = BitAnd(copy _66, copy _67);"###, r###"_69 = Eq(copy _68, const 0_usize);"###], r###"assert(copy _69, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::ALIGN, copy _66) -> [success: bb53, unwind unreachable];"###⟩,
    ⟨[], r###"_25 = Reg::concat(move _26) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[], r###"_31 = Reg::nullable(copy _18) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _31) -> [0: bb36, otherwise: bb32];"###⟩,
    ⟨[], r###"_33 = Box::<[Reg; 2]>::new_uninit() -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[r###"_35 = &_19;"###], r###"_34 = derivative::<impl Reg>::derivative(move _35, copy _2, copy _3) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨[r###"_53 = copy (_33.0: std::ptr::Unique<std::mem::MaybeUninit<[residual::Reg; 2]>>) as *const std::mem::MaybeUninit<[residual::Reg; 2]> (BoxDerefTransmute);"###, r###"_60 = copy _53 as *const () (PtrToPtr);"###, r###"_61 = copy _60 as usize (Transmute);"###, r###"_62 = Sub(const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_63 = BitAnd(copy _61, copy _62);"###, r###"_64 = Eq(copy _63, const 0_usize);"###], r###"assert(copy _64, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::ALIGN, copy _61) -> [success: bb52, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = Reg::alt(move _32) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[r###"_11 = copy _25;"###], r###"goto -> bb37;"###⟩,
    ⟨[], r###"drop(_19) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"_39 = core::slice::<impl [Reg]>::iter(copy _40) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨[r###"_42 = &_2;"###, r###"_41 = {closure@src/derivative.rs:108:44: 108:47} { ch: move _42, cache: copy _3 };"###], r###"_38 = <std::slice::Iter<'_, Reg> as Iterator>::map::<Reg, {closure@src/derivative.rs:108:44: 108:47}>(move _39, move _41) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[], r###"_37 = <std::iter::Map<std::slice::Iter<'_, Reg>, {closure@src/derivative.rs:108:44: 108:47}> as Iterator>::collect::<Vec<Reg>>(move _38) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = Reg::alt(move _37) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"_46 = derivative::<impl Reg>::derivative(copy _43, copy _2, copy _3) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[], r###"_47 = <Reg as Clone>::clone(copy _1) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨[r###"_54 = copy (_45.0: std::ptr::Unique<std::mem::MaybeUninit<[residual::Reg; 2]>>) as *const std::mem::MaybeUninit<[residual::Reg; 2]> (BoxDerefTransmute);"###, r###"_55 = copy _54 as *const () (PtrToPtr);"###, r###"_56 = copy _55 as usize (Transmute);"###, r###"_57 = Sub(const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_58 = BitAnd(copy _56, copy _57);"###, r###"_59 = Eq(copy _58, const 0_usize);"###], r###"assert(copy _59, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::ALIGN, copy _56) -> [success: bb51, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = Reg::concat(move _44) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[r###"_49 = move _4;"###, r###"_51 = &_11;"###], r###"_50 = <Reg as Clone>::clone(move _51) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨[], r###"_48 = HashMap::<(Reg, char), Reg>::insert(copy _3, move _49, move _50) -> [return: bb48, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_48) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨[r###"_0 = move _11;"###], r###"goto -> bb50;"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[r###"_82 = copy _54 as *const () (PtrToPtr);"###, r###"_83 = copy _82 as usize (Transmute);"###, r###"_84 = Ne(const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);"###, r###"_85 = Eq(copy _83, const 0_usize);"###, r###"_86 = BitAnd(copy _85, copy _84);"###, r###"_87 = Not(copy _86);"###], r###"assert(copy _87, "null pointer dereference occurred") -> [success: bb56, unwind unreachable];"###⟩,
    ⟨[r###"_76 = copy _53 as *const () (PtrToPtr);"###, r###"_77 = copy _76 as usize (Transmute);"###, r###"_78 = Ne(const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);"###, r###"_79 = Eq(copy _77, const 0_usize);"###, r###"_80 = BitAnd(copy _79, copy _78);"###, r###"_81 = Not(copy _80);"###], r###"assert(copy _81, "null pointer dereference occurred") -> [success: bb55, unwind unreachable];"###⟩,
    ⟨[r###"_70 = copy _52 as *const () (PtrToPtr);"###, r###"_71 = copy _70 as usize (Transmute);"###, r###"_72 = Ne(const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);"###, r###"_73 = Eq(copy _71, const 0_usize);"###, r###"_74 = BitAnd(copy _73, copy _72);"###, r###"_75 = Not(copy _74);"###], r###"assert(copy _75, "null pointer dereference occurred") -> [success: bb54, unwind unreachable];"###⟩,
    ⟨[r###"(((*_52).1: std::mem::ManuallyDrop<[residual::Reg; 2]>).0: [residual::Reg; 2]) = [move _28, move _29];"###], r###"_26 = std::boxed::box_assume_init_into_vec_unsafe::<Reg, 2>(copy _27) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[r###"(((*_53).1: std::mem::ManuallyDrop<[residual::Reg; 2]>).0: [residual::Reg; 2]) = [copy _25, move _34];"###], r###"_32 = std::boxed::box_assume_init_into_vec_unsafe::<Reg, 2>(copy _33) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨[r###"(((*_54).1: std::mem::ManuallyDrop<[residual::Reg; 2]>).0: [residual::Reg; 2]) = [move _46, move _47];"###], r###"_44 = std::boxed::box_assume_init_into_vec_unsafe::<Reg, 2>(copy _45) -> [return: bb45, unwind unreachable];"###⟩]⟩

def pin36702 : Body :=
  ⟨36702, 36711, 36721, r###"fn derivative::<impl at src/derivative.rs:30:1: 30:9>::derivative::{closure#0}(_1: &mut {closure@src/derivative.rs:108:44: 108:47}, _2: &Reg) -> Reg {"###, 1, [
    ⟨[r###"_4 = no_retag copy ((*_1).0: &char);"###, r###"_3 = copy (*_4);"###, r###"_5 = no_retag copy ((*_1).1: &mut std::collections::HashMap<(residual::Reg, char), residual::Reg>);"###], r###"_0 = derivative::<impl Reg>::derivative(copy _2, move _3, copy _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin38625 : Body :=
  ⟨38625, 38628, 38631, r###"fn derivative::<impl at src/derivative.rs:400:30: 400:37>::default() -> DerivativeBackend {"###, 1, [
    ⟨[], r###"return;"###⟩]⟩

def pin38633 : Body :=
  ⟨38633, 38637, 38641, r###"fn derivative::<impl at src/derivative.rs:403:1: 403:43>::name(_1: &DerivativeBackend) -> &str {"###, 1, [
    ⟨[r###"_0 = const "brzozowski_derivatives";"###], r###"return;"###⟩]⟩

def pin38648 : Body :=
  ⟨38648, 38652, 38656, r###"fn derivative::<impl at src/derivative.rs:403:1: 403:43>::version(_1: &DerivativeBackend) -> &str {"###, 1, [
    ⟨[r###"_0 = const "0.1.2";"###], r###"return;"###⟩]⟩

def pin38750 : Body :=
  ⟨38750, 38758, 38765, r###"fn derivative::<impl at src/derivative.rs:403:1: 403:43>::match_input(_1: &DerivativeBackend, _2: &Expr, _3: &Nfa, _4: &str, _5: &Config) -> BackendResult {"###, 1, [
    ⟨[], r###"_0 = match_brzozowski(copy _2, copy _4, copy _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin38767 : Body :=
  ⟨38767, 38794, 38842, r###"fn derivative::<impl at src/derivative.rs:492:1: 492:22>::new(_1: Reg) -> ResidualInterner {"###, 1, [
    ⟨[], r###"_2 = HashMap::<Reg, usize>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = &mut _2;"###, r###"_6 = &_1;"###], r###"_5 = <Reg as Clone>::clone(move _6) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = HashMap::<Reg, usize>::insert(move _4, move _5, const 0_usize) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_7 = move _2;"###], r###"_9 = Box::<[Reg; 1]>::new_uninit() -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_10 = copy (_9.0: std::ptr::Unique<std::mem::MaybeUninit<[residual::Reg; 1]>>) as *const std::mem::MaybeUninit<[residual::Reg; 1]> (BoxDerefTransmute);"###, r###"_11 = copy _10 as *const () (PtrToPtr);"###, r###"_12 = copy _11 as usize (Transmute);"###, r###"_13 = Sub(const <std::mem::MaybeUninit<[residual::Reg; 1]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_14 = BitAnd(copy _12, copy _13);"###, r###"_15 = Eq(copy _14, const 0_usize);"###], r###"assert(copy _15, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[residual::Reg; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _12) -> [success: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_0 = ResidualInterner { ids: move _7, states: move _8 };"###], r###"return;"###⟩,
    ⟨[r###"_16 = copy _10 as *const () (PtrToPtr);"###, r###"_17 = copy _16 as usize (Transmute);"###, r###"_18 = Ne(const <std::mem::MaybeUninit<[residual::Reg; 1]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);"###, r###"_19 = Eq(copy _17, const 0_usize);"###, r###"_20 = BitAnd(copy _19, copy _18);"###, r###"_21 = Not(copy _20);"###], r###"assert(copy _21, "null pointer dereference occurred") -> [success: bb7, unwind unreachable];"###⟩,
    ⟨[r###"(((*_10).1: std::mem::ManuallyDrop<[residual::Reg; 1]>).0: [residual::Reg; 1]) = [copy _1];"###], r###"_8 = std::boxed::box_assume_init_into_vec_unsafe::<Reg, 1>(copy _9) -> [return: bb5, unwind unreachable];"###⟩]⟩

def pin38844 : Body :=
  ⟨38844, 38874, 38944, r###"fn derivative::<impl at src/derivative.rs:492:1: 492:22>::intern(_1: &mut ResidualInterner, _2: Reg, _3: usize) -> std::option::Option<usize> {"###, 1, [
    ⟨[r###"_5 = &((*_1).0: std::collections::HashMap<residual::Reg, usize>);"###, r###"_6 = &_2;"###], r###"_4 = HashMap::<Reg, usize>::get::<Reg>(move _5, copy _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_7 = discriminant(_4);"###], r###"switchInt(move _7) -> [1: bb2, 0: bb3, otherwise: bb13];"###⟩,
    ⟨[r###"_21 = no_retag copy ((_4 as Some).0: &usize);"###, r###"_8 = copy (*_21);"###, r###"_0 = std::option::Option::<usize>::Some(copy _8);"###], r###"goto -> bb11;"###⟩,
    ⟨[r###"_11 = &((*_1).1: std::vec::Vec<residual::Reg>);"###], r###"_10 = Vec::<Reg>::len(move _11) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_9 = Ge(move _10, copy _3);"###], r###"switchInt(move _9) -> [0: bb6, otherwise: bb5];"###⟩,
    ⟨[r###"_0 = std::option::Option::<usize>::None;"###], r###"goto -> bb11;"###⟩,
    ⟨[r###"_13 = &((*_1).1: std::vec::Vec<residual::Reg>);"###], r###"_12 = Vec::<Reg>::len(move _13) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_15 = &mut ((*_1).1: std::vec::Vec<residual::Reg>);"###, r###"_17 = &_2;"###], r###"_16 = <Reg as Clone>::clone(move _17) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = Vec::<Reg>::push(move _15, move _16) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_19 = &mut ((*_1).0: std::collections::HashMap<residual::Reg, usize>);"###, r###"_20 = move _2;"###], r###"_18 = HashMap::<Reg, usize>::insert(move _19, move _20, copy _12) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_0 = std::option::Option::<usize>::Some(copy _12);"###], r###"goto -> bb12;"###⟩,
    ⟨[], r###"drop(_2) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"unreachable;"###⟩]⟩

def pin38946 : Body :=
  ⟨38946, 39094, 39392, r###"fn match_brzozowski(_1: &Expr, _2: &str, _3: &Config) -> BackendResult {"###, 1, [
    ⟨[], r###"_4 = Instant::now() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_6 = copy ((*_3).2: u64);"###], r###"_5 = Duration::from_millis(move _6) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_8 = from_expr(copy _1) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = ResidualInterner::new(move _8) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_9 = HashMap::<(usize, char), usize>::new() -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"_10 = HashMap::<(Reg, char), Reg>::new() -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_11 = const 0_usize;"###, r###"_12 = const 0_usize;"###], r###"_14 = core::str::<impl str>::chars(copy _2) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_13 = <Chars<'_> as IntoIterator>::into_iter(move _14) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_15 = move _13;"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_17 = &mut _15;"###], r###"_16 = <Chars<'_> as Iterator>::next(copy _17) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_18 = discriminant(_16);"###], r###"switchInt(move _18) -> [0: bb39, 1: bb12, otherwise: bb11];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_19 = copy ((_16 as Some).0: char);"###, r###"_23 = &_4;"###], r###"_22 = Instant::elapsed(move _23) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_21 = &_22;"###, r###"_24 = &_5;"###], r###"_20 = <Duration as PartialOrd>::ge(move _21, move _24) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _20) -> [0: bb19, otherwise: bb15];"###⟩,
    ⟨[r###"_25 = BackendStatus::Timeout;"###, r###"_26 = std::option::Option::<std::string::String>::None;"###, r###"_27 = std::option::Option::<std::string::String>::None;"###, r###"_29 = &(_7.1: std::vec::Vec<residual::Reg>);"###], r###"_28 = Vec::<Reg>::len(move _29) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_30 = copy _12;"###, r###"_34 = &_4;"###], r###"_33 = Instant::elapsed(move _34) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_32 = &_33;"###], r###"_31 = Duration::as_millis(move _32) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_0 = BackendResult { status: move _25, witness: move _26, relation: move _27, visited_states: move _28, generated_transitions: move _30, analysis_ms: move _31, witness_extraction_ms: const 0_u128 };"###], r###"goto -> bb53;"###⟩,
    ⟨[r###"_35 = AddWithOverflow(copy _12, const 1_usize);"###], r###"assert(!move (_35.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _12, const 1_usize) -> [success: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_12 = move (_35.0: usize);"###, r###"_38 = &_9;"###, r###"_41 = copy _11;"###, r###"_40 = (move _41, copy _19);"###, r###"_39 = &_40;"###], r###"_37 = HashMap::<(usize, char), usize>::get::<(usize, char)>(move _38, copy _39) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[r###"_42 = discriminant(_37);"###], r###"switchInt(move _42) -> [0: bb22, 1: bb23, otherwise: bb11];"###⟩,
    ⟨[r###"_46 = &(_7.1: std::vec::Vec<residual::Reg>);"###, r###"_47 = copy _11;"###], r###"_45 = <Vec<Reg> as std::ops::Index<usize>>::index(move _46, move _47) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_98 = no_retag copy ((_37 as Some).0: &usize);"###, r###"_43 = copy (*_98);"###, r###"_36 = copy _43;"###], r###"goto -> bb33;"###⟩,
    ⟨[r###"_48 = &mut _10;"###], r###"_44 = derivative::<impl Reg>::derivative(copy _45, copy _19, copy _48) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_50 = &mut _7;"###, r###"_51 = copy ((*_3).1: usize);"###], r###"_49 = ResidualInterner::intern(move _50, copy _44, move _51) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[r###"_52 = discriminant(_49);"###], r###"switchInt(move _52) -> [0: bb27, 1: bb28, otherwise: bb11];"###⟩,
    ⟨[r###"_58 = BackendStatus::StateLimit;"###, r###"_59 = std::option::Option::<std::string::String>::None;"###, r###"_60 = std::option::Option::<std::string::String>::None;"###, r###"_62 = &(_7.1: std::vec::Vec<residual::Reg>);"###], r###"_61 = Vec::<Reg>::len(move _62) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[r###"_53 = copy ((_49 as Some).0: usize);"###, r###"_55 = &mut _9;"###, r###"_57 = copy _11;"###, r###"_56 = (move _57, copy _19);"###], r###"_54 = HashMap::<(usize, char), usize>::insert(move _55, move _56, copy _53) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[r###"_36 = copy _53;"###], r###"goto -> bb33;"###⟩,
    ⟨[r###"_63 = copy _12;"###, r###"_67 = &_4;"###], r###"_66 = Instant::elapsed(move _67) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[r###"_65 = &_66;"###], r###"_64 = Duration::as_millis(move _65) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[r###"_0 = BackendResult { status: move _58, witness: move _59, relation: move _60, visited_states: move _61, generated_transitions: move _63, analysis_ms: move _64, witness_extraction_ms: const 0_u128 };"###], r###"goto -> bb53;"###⟩,
    ⟨[r###"_68 = copy _36;"###, r###"_11 = move _68;"###, r###"_72 = &(_7.1: std::vec::Vec<residual::Reg>);"###, r###"_73 = copy _11;"###], r###"_71 = <Vec<Reg> as std::ops::Index<usize>>::index(move _72, move _73) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨[], r###"_70 = Reg::kind(copy _71) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨[r###"_74 = discriminant((*_70));"###], r###"switchInt(move _74) -> [0: bb37, otherwise: bb36];"###⟩,
    ⟨[r###"_69 = const false;"###], r###"goto -> bb38;"###⟩,
    ⟨[r###"_69 = const true;"###], r###"goto -> bb38;"###⟩,
    ⟨[], r###"switchInt(move _69) -> [0: bb9, otherwise: bb39];"###⟩,
    ⟨[r###"_78 = &_4;"###], r###"_77 = Instant::elapsed(move _78) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[r###"_76 = &_77;"###], r###"_75 = Duration::as_millis(move _76) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[r###"_80 = &(_7.1: std::vec::Vec<residual::Reg>);"###, r###"_81 = copy _11;"###], r###"_79 = <Vec<Reg> as std::ops::Index<usize>>::index(move _80, move _81) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨[], r###"_82 = Reg::nullable(copy _79) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _82) -> [0: bb48, otherwise: bb44];"###⟩,
    ⟨[r###"_83 = BackendStatus::Found;"###], r###"_85 = <str as ToOwned>::to_owned(copy _2) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[r###"_84 = std::option::Option::<std::string::String>::Some(move _85);"###, r###"_88 = const report::relation::IN_LANGUAGE;"###], r###"_87 = <str as ToOwned>::to_owned(move _88) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[r###"_86 = std::option::Option::<std::string::String>::Some(move _87);"###, r###"_90 = &(_7.1: std::vec::Vec<residual::Reg>);"###], r###"_89 = Vec::<Reg>::len(move _90) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨[r###"_91 = copy _12;"###, r###"_0 = BackendResult { status: move _83, witness: move _84, relation: move _86, visited_states: move _89, generated_transitions: move _91, analysis_ms: copy _75, witness_extraction_ms: const 0_u128 };"###], r###"goto -> bb50;"###⟩,
    ⟨[r###"_92 = BackendStatus::Exhausted;"###, r###"_93 = std::option::Option::<std::string::String>::None;"###, r###"_94 = std::option::Option::<std::string::String>::None;"###, r###"_96 = &(_7.1: std::vec::Vec<residual::Reg>);"###], r###"_95 = Vec::<Reg>::len(move _96) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨[r###"_97 = copy _12;"###, r###"_0 = BackendResult { status: move _92, witness: move _93, relation: move _94, visited_states: move _95, generated_transitions: move _97, analysis_ms: copy _75, witness_extraction_ms: const 0_u128 };"###], r###"goto -> bb50;"###⟩,
    ⟨[], r###"drop(_10) -> [return: bb51, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_9) -> [return: bb52, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_7) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_10) -> [return: bb54, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_9) -> [return: bb55, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_7) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin46677 : Body :=
  ⟨46677, 46680, 46683, r###"fn hkc::<impl at src/hkc.rs:475:30: 475:37>::default() -> HkcBackend {"###, 1, [
    ⟨[], r###"return;"###⟩]⟩

def pin46685 : Body :=
  ⟨46685, 46689, 46693, r###"fn hkc::<impl at src/hkc.rs:478:1: 478:36>::name(_1: &HkcBackend) -> &str {"###, 1, [
    ⟨[r###"_0 = const "hkc";"###], r###"return;"###⟩]⟩

def pin46699 : Body :=
  ⟨46699, 46703, 46707, r###"fn hkc::<impl at src/hkc.rs:478:1: 478:36>::version(_1: &HkcBackend) -> &str {"###, 1, [
    ⟨[r###"_0 = const "0.1.2";"###], r###"return;"###⟩]⟩

def pin50493 : Body :=
  ⟨50493, 50496, 50499, r###"fn minimize::<impl at src/minimize.rs:575:30: 575:37>::default() -> MinimizedBackend {"###, 1, [
    ⟨[], r###"return;"###⟩]⟩

def pin50501 : Body :=
  ⟨50501, 50505, 50509, r###"fn minimize::<impl at src/minimize.rs:578:1: 578:42>::name(_1: &MinimizedBackend) -> &str {"###, 1, [
    ⟨[r###"_0 = const "minimized_dfa";"###], r###"return;"###⟩]⟩

def pin50515 : Body :=
  ⟨50515, 50519, 50523, r###"fn minimize::<impl at src/minimize.rs:578:1: 578:42>::version(_1: &MinimizedBackend) -> &str {"###, 1, [
    ⟨[r###"_0 = const "0.1.2";"###], r###"return;"###⟩]⟩

def pin50974 : Body :=
  ⟨50974, 50982, 50993, r###"fn nfa::<impl at src/nfa.rs:4:10: 4:15>::clone(_1: &Transition) -> Transition {"###, 1, [
    ⟨[r###"_3 = &((*_1).0: charset::CharSet);"###], r###"_2 = <CharSet as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_5 = &((*_1).1: usize);"###, r###"_4 = copy (*_5);"###, r###"_0 = Transition { set: move _2, target: move _4 };"###], r###"return;"###⟩]⟩

def pin51037 : Body :=
  ⟨51037, 51045, 51059, r###"fn nfa::<impl at src/nfa.rs:10:10: 10:15>::clone(_1: &State) -> State {"###, 1, [
    ⟨[r###"_3 = &((*_1).0: std::vec::Vec<usize>);"###], r###"_2 = <Vec<usize> as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_5 = &((*_1).1: std::vec::Vec<nfa::Transition>);"###], r###"_4 = <Vec<Transition> as Clone>::clone(copy _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_0 = State { epsilon: move _2, transitions: move _4 };"###], r###"return;"###⟩]⟩

def pin51289 : Body :=
  ⟨51289, 51360, 51488, r###"fn nfa::<impl at src/nfa.rs:29:1: 29:9>::reversed(_1: &Nfa) -> Nfa {"###, 1, [
    ⟨[], r###"_3 = <State as Default>::default() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_5 = &((*_1).0: std::vec::Vec<nfa::State>);"###], r###"_4 = Vec::<State>::len(move _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_2 = std::vec::from_elem::<State>(move _3, move _4) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_10 = &((*_1).0: std::vec::Vec<nfa::State>);"###], r###"_9 = <Vec<State> as Deref>::deref(move _10) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_8 = core::slice::<impl [State]>::iter(copy _9) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = <std::slice::Iter<'_, State> as Iterator>::enumerate(move _8) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_6 = <Enumerate<std::slice::Iter<'_, State>> as IntoIterator>::into_iter(move _7) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_11 = move _6;"###], r###"goto -> bb8;"###⟩,
    ⟨[r###"_13 = &mut _11;"###], r###"_12 = <Enumerate<std::slice::Iter<'_, State>> as Iterator>::next(copy _13) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_14 = discriminant(_12);"###], r###"switchInt(move _14) -> [0: bb12, 1: bb11, otherwise: bb10];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_15 = copy (((_12 as Some).0: (usize, &nfa::State)).0: usize);"###, r###"_16 = copy (((_12 as Some).0: (usize, &nfa::State)).1: &nfa::State);"###, r###"_18 = &((*_16).0: std::vec::Vec<usize>);"###], r###"_17 = <&Vec<usize> as IntoIterator>::into_iter(move _18) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_43 = move _2;"###, r###"_44 = copy ((*_1).2: usize);"###, r###"_45 = copy ((*_1).1: usize);"###, r###"_0 = Nfa { states: move _43, start: move _44, accept: move _45 };"###], r###"return;"###⟩,
    ⟨[r###"_19 = move _17;"###], r###"goto -> bb14;"###⟩,
    ⟨[r###"_21 = &mut _19;"###], r###"_20 = <std::slice::Iter<'_, usize> as Iterator>::next(copy _21) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_22 = discriminant(_20);"###], r###"switchInt(move _22) -> [0: bb17, 1: bb16, otherwise: bb10];"###⟩,
    ⟨[r###"_46 = no_retag copy ((_20 as Some).0: &usize);"###, r###"_23 = copy (*_46);"###, r###"_27 = &mut _2;"###], r###"_26 = <Vec<State> as IndexMut<usize>>::index_mut(move _27, copy _23) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_29 = &((*_16).1: std::vec::Vec<nfa::Transition>);"###], r###"_28 = <&Vec<Transition> as IntoIterator>::into_iter(move _29) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_25 = &mut ((*_26).0: std::vec::Vec<usize>);"###], r###"_24 = Vec::<usize>::push(move _25, copy _15) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_30 = move _28;"###], r###"goto -> bb20;"###⟩,
    ⟨[r###"_32 = &mut _30;"###], r###"_31 = <std::slice::Iter<'_, Transition> as Iterator>::next(copy _32) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[r###"_33 = discriminant(_31);"###], r###"switchInt(move _33) -> [0: bb8, 1: bb22, otherwise: bb10];"###⟩,
    ⟨[r###"_34 = copy ((_31 as Some).0: &nfa::Transition);"###, r###"_38 = &mut _2;"###, r###"_39 = copy ((*_34).1: usize);"###], r###"_37 = <Vec<State> as IndexMut<usize>>::index_mut(move _38, move _39) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_36 = &mut ((*_37).1: std::vec::Vec<nfa::Transition>);"###, r###"_42 = &((*_34).0: charset::CharSet);"###], r###"_41 = <CharSet as Clone>::clone(move _42) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_40 = Transition { set: move _41, target: copy _15 };"###], r###"_35 = Vec::<Transition>::push(move _36, move _40) -> [return: bb20, unwind unreachable];"###⟩]⟩

def pin58594 : Body :=
  ⟨58594, 58597, 58600, r###"fn portfolio::<impl at src/portfolio.rs:44:30: 44:37>::default() -> PortfolioBackend {"###, 1, [
    ⟨[], r###"return;"###⟩]⟩

def pin58602 : Body :=
  ⟨58602, 58606, 58610, r###"fn portfolio::<impl at src/portfolio.rs:47:1: 47:42>::name(_1: &PortfolioBackend) -> &str {"###, 1, [
    ⟨[r###"_0 = const "portfolio";"###], r###"return;"###⟩]⟩

def pin58616 : Body :=
  ⟨58616, 58620, 58624, r###"fn portfolio::<impl at src/portfolio.rs:47:1: 47:42>::version(_1: &PortfolioBackend) -> &str {"###, 1, [
    ⟨[r###"_0 = const "0.1.2";"###], r###"return;"###⟩]⟩

def pin69602 : Body :=
  ⟨69602, 69627, 69689, r###"fn residual::<impl at src/residual.rs:42:10: 42:15>::clone(_1: &RegKind) -> RegKind {"###, 1, [
    ⟨[r###"_2 = discriminant((*_1));"###], r###"switchInt(move _2) -> [0: bb7, 1: bb6, 2: bb5, 3: bb4, 4: bb3, 5: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_9 = &(((*_1) as Star).0: residual::Reg);"###], r###"_10 = <Reg as Clone>::clone(copy _9) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_7 = &(((*_1) as Alt).0: std::vec::Vec<residual::Reg>);"###], r###"_8 = <Vec<Reg> as Clone>::clone(copy _7) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_5 = &(((*_1) as Concat).0: std::vec::Vec<residual::Reg>);"###], r###"_6 = <Vec<Reg> as Clone>::clone(copy _5) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_3 = &(((*_1) as Atom).0: charset::CharSet);"###], r###"_4 = <CharSet as Clone>::clone(copy _3) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_0 = RegKind::Eps;"###], r###"goto -> bb12;"###⟩,
    ⟨[r###"_0 = RegKind::Null;"###], r###"goto -> bb12;"###⟩,
    ⟨[r###"_0 = RegKind::Atom(move _4);"###], r###"goto -> bb12;"###⟩,
    ⟨[r###"_0 = RegKind::Concat(move _6);"###], r###"goto -> bb12;"###⟩,
    ⟨[r###"_0 = RegKind::Alt(move _8);"###], r###"goto -> bb12;"###⟩,
    ⟨[r###"_0 = RegKind::Star(move _10);"###], r###"goto -> bb12;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin69824 : Body :=
  ⟨69824, 69883, 69974, r###"fn residual::<impl at src/residual.rs:42:28: 42:37>::eq(_1: &RegKind, _2: &RegKind) -> bool {"###, 1, [
    ⟨[r###"_4 = discriminant((*_1));"###, r###"_5 = discriminant((*_2));"###, r###"_3 = Eq(move _4, move _5);"###], r###"switchInt(move _3) -> [0: bb2, otherwise: bb1];"###⟩,
    ⟨[r###"_6 = (copy _1, copy _2);"###, r###"_28 = no_retag copy (_6.0: &residual::RegKind);"###, r###"_11 = discriminant((*_28));"###], r###"switchInt(move _11) -> [2: bb4, 3: bb5, 4: bb6, 5: bb7, otherwise: bb3];"###⟩,
    ⟨[r###"_0 = const false;"###], r###"goto -> bb12;"###⟩,
    ⟨[r###"_0 = const true;"###], r###"goto -> bb12;"###⟩,
    ⟨[r###"_29 = no_retag copy (_6.1: &residual::RegKind);"###, r###"_7 = discriminant((*_29));"###], r###"switchInt(move _7) -> [2: bb11, otherwise: bb3];"###⟩,
    ⟨[r###"_30 = no_retag copy (_6.1: &residual::RegKind);"###, r###"_8 = discriminant((*_30));"###], r###"switchInt(move _8) -> [3: bb10, otherwise: bb3];"###⟩,
    ⟨[r###"_31 = no_retag copy (_6.1: &residual::RegKind);"###, r###"_9 = discriminant((*_31));"###], r###"switchInt(move _9) -> [4: bb9, otherwise: bb3];"###⟩,
    ⟨[r###"_32 = no_retag copy (_6.1: &residual::RegKind);"###, r###"_10 = discriminant((*_32));"###], r###"switchInt(move _10) -> [5: bb8, otherwise: bb3];"###⟩,
    ⟨[r###"_33 = no_retag copy (_6.0: &residual::RegKind);"###, r###"_24 = &(((*_33) as Star).0: residual::Reg);"###, r###"_34 = no_retag copy (_6.1: &residual::RegKind);"###, r###"_25 = &(((*_34) as Star).0: residual::Reg);"###, r###"_26 = &_24;"###, r###"_27 = &_25;"###], r###"_0 = <&Reg as PartialEq>::eq(move _26, move _27) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_35 = no_retag copy (_6.0: &residual::RegKind);"###, r###"_20 = &(((*_35) as Alt).0: std::vec::Vec<residual::Reg>);"###, r###"_36 = no_retag copy (_6.1: &residual::RegKind);"###, r###"_21 = &(((*_36) as Alt).0: std::vec::Vec<residual::Reg>);"###, r###"_22 = &_20;"###, r###"_23 = &_21;"###], r###"_0 = <&Vec<Reg> as PartialEq>::eq(move _22, move _23) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_37 = no_retag copy (_6.0: &residual::RegKind);"###, r###"_16 = &(((*_37) as Concat).0: std::vec::Vec<residual::Reg>);"###, r###"_38 = no_retag copy (_6.1: &residual::RegKind);"###, r###"_17 = &(((*_38) as Concat).0: std::vec::Vec<residual::Reg>);"###, r###"_18 = &_16;"###, r###"_19 = &_17;"###], r###"_0 = <&Vec<Reg> as PartialEq>::eq(move _18, move _19) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_39 = no_retag copy (_6.0: &residual::RegKind);"###, r###"_12 = &(((*_39) as Atom).0: charset::CharSet);"###, r###"_40 = no_retag copy (_6.1: &residual::RegKind);"###, r###"_13 = &(((*_40) as Atom).0: charset::CharSet);"###, r###"_14 = &_12;"###, r###"_15 = &_13;"###], r###"_0 = <&CharSet as PartialEq>::eq(move _14, move _15) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin69976 : Body :=
  ⟨69976, 70001, 70035, r###"fn residual::<impl at src/residual.rs:42:39: 42:43>::hash(_1: &RegKind, _2: &mut __H) -> () {"###, 1, [
    ⟨[r###"_5 = discriminant((*_1));"###, r###"_4 = &_5;"###], r###"_3 = <isize as Hash>::hash::<__H>(copy _4, copy _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_6 = discriminant((*_1));"###], r###"switchInt(move _6) -> [2: bb5, 3: bb4, 4: bb3, 5: bb2, otherwise: bb6];"###⟩,
    ⟨[r###"_10 = &(((*_1) as Star).0: residual::Reg);"###], r###"_0 = <Reg as Hash>::hash::<__H>(copy _10, copy _2) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_9 = &(((*_1) as Alt).0: std::vec::Vec<residual::Reg>);"###], r###"_0 = <Vec<Reg> as Hash>::hash::<__H>(copy _9, copy _2) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_8 = &(((*_1) as Concat).0: std::vec::Vec<residual::Reg>);"###], r###"_0 = <Vec<Reg> as Hash>::hash::<__H>(copy _8, copy _2) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_7 = &(((*_1) as Atom).0: charset::CharSet);"###], r###"_0 = <CharSet as Hash>::hash::<__H>(copy _7, copy _2) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin70037 : Body :=
  ⟨70037, 70048, 70065, r###"fn compute_hash(_1: &RegKind) -> u64 {"###, 1, [
    ⟨[], r###"_2 = DefaultHasher::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = &mut _2;"###], r###"_3 = <RegKind as Hash>::hash::<DefaultHasher>(copy _1, copy _4) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_5 = &_2;"###], r###"_0 = <DefaultHasher as Hasher>::finish(move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin70067 : Body :=
  ⟨70067, 70073, 70082, r###"fn residual::<impl at src/residual.rs:75:10: 75:15>::clone(_1: &Reg) -> Reg {"###, 1, [
    ⟨[r###"_3 = &((*_1).0: std::rc::Rc<(residual::RegKind, u64)>);"###], r###"_2 = <Rc<(RegKind, u64)> as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Reg(move _2);"###], r###"return;"###⟩]⟩

def pin70110 : Body :=
  ⟨70110, 70119, 70132, r###"fn residual::<impl at src/residual.rs:78:1: 78:18>::hash(_1: &Reg, _2: &mut H) -> () {"###, 1, [
    ⟨[r###"_6 = &((*_1).0: std::rc::Rc<(residual::RegKind, u64)>);"###], r###"_5 = <Rc<(RegKind, u64)> as AsRef<(RegKind, u64)>>::as_ref(move _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = &((*_5).1: u64);"###], r###"_3 = <u64 as Hash>::hash::<H>(move _4, copy _2) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin70134 : Body :=
  ⟨70134, 70152, 70193, r###"fn residual::<impl at src/residual.rs:85:1: 85:23>::eq(_1: &Reg, _2: &Reg) -> bool {"###, 1, [
    ⟨[r###"_6 = &((*_1).0: std::rc::Rc<(residual::RegKind, u64)>);"###], r###"_5 = <Rc<(RegKind, u64)> as AsRef<(RegKind, u64)>>::as_ref(move _6) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = copy ((*_5).1: u64);"###, r###"_9 = &((*_2).0: std::rc::Rc<(residual::RegKind, u64)>);"###], r###"_8 = <Rc<(RegKind, u64)> as AsRef<(RegKind, u64)>>::as_ref(move _9) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_7 = copy ((*_8).1: u64);"###, r###"_3 = Eq(move _4, move _7);"###], r###"switchInt(move _3) -> [0: bb4, otherwise: bb3];"###⟩,
    ⟨[r###"_12 = &((*_1).0: std::rc::Rc<(residual::RegKind, u64)>);"###], r###"_11 = <Rc<(RegKind, u64)> as AsRef<(RegKind, u64)>>::as_ref(move _12) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_0 = const false;"###], r###"goto -> bb7;"###⟩,
    ⟨[r###"_10 = &((*_11).0: residual::RegKind);"###, r###"_15 = &((*_2).0: std::rc::Rc<(residual::RegKind, u64)>);"###], r###"_14 = <Rc<(RegKind, u64)> as AsRef<(RegKind, u64)>>::as_ref(move _15) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_13 = &((*_14).0: residual::RegKind);"###], r###"_0 = <RegKind as PartialEq>::eq(move _10, move _13) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin70195 : Body :=
  ⟨70195, 70201, 70210, r###"fn residual::<impl at src/residual.rs:96:1: 96:9>::kind(_1: &Reg) -> &RegKind {"###, 1, [
    ⟨[r###"_3 = &((*_1).0: std::rc::Rc<(residual::RegKind, u64)>);"###], r###"_2 = <Rc<(RegKind, u64)> as AsRef<(RegKind, u64)>>::as_ref(move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_0 = &((*_2).0: residual::RegKind);"###], r###"return;"###⟩]⟩

def pin70212 : Body :=
  ⟨70212, 70223, 70237, r###"fn residual::<impl at src/residual.rs:96:1: 96:9>::wrap(_1: RegKind) -> Reg {"###, 1, [
    ⟨[r###"_3 = &_1;"###], r###"_2 = compute_hash(copy _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_5 = (copy _1, copy _2);"###], r###"_4 = Rc::<(RegKind, u64)>::new(move _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Reg(move _4);"###], r###"return;"###⟩]⟩

def pin70239 : Body :=
  ⟨70239, 70243, 70251, r###"fn residual::<impl at src/residual.rs:96:1: 96:9>::null() -> Reg {"###, 1, [
    ⟨[r###"_1 = RegKind::Null;"###], r###"_0 = Reg::wrap(move _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin70253 : Body :=
  ⟨70253, 70257, 70265, r###"fn residual::<impl at src/residual.rs:96:1: 96:9>::eps() -> Reg {"###, 1, [
    ⟨[r###"_1 = RegKind::Eps;"###], r###"_0 = Reg::wrap(move _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin70267 : Body :=
  ⟨70267, 70276, 70309, r###"fn residual::<impl at src/residual.rs:96:1: 96:9>::atom(_1: CharSet) -> Reg {"###, 1, [
    ⟨[r###"_6 = const false;"###, r###"_6 = const true;"###, r###"_3 = &_1;"###], r###"_2 = CharSet::is_empty(move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _2) -> [0: bb3, otherwise: bb2];"###⟩,
    ⟨[], r###"_0 = Reg::null() -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_6 = const false;"###, r###"_5 = move _1;"###, r###"_4 = RegKind::Atom(move _5);"###], r###"_0 = Reg::wrap(move _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy _6) -> [0: bb5, otherwise: bb6];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"drop(_1) -> [return: bb5, unwind unreachable];"###⟩]⟩

def pin70311 : Body :=
  ⟨70311, 70321, 70361, r###"fn residual::<impl at src/residual.rs:96:1: 96:9>::star(_1: Reg) -> Reg {"###, 1, [
    ⟨[r###"_7 = const false;"###, r###"_7 = const true;"###, r###"_3 = &_1;"###], r###"_2 = Reg::kind(move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_4 = discriminant((*_2));"###], r###"switchInt(move _4) -> [0: bb4, 1: bb4, 5: bb3, otherwise: bb2];"###⟩,
    ⟨[r###"_7 = const false;"###, r###"_6 = move _1;"###, r###"_5 = RegKind::Star(move _6);"###], r###"_0 = Reg::wrap(move _5) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_7 = const false;"###, r###"_0 = move _1;"###], r###"goto -> bb5;"###⟩,
    ⟨[], r###"_0 = Reg::eps() -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy _7) -> [0: bb6, otherwise: bb7];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"drop(_1) -> [return: bb6, unwind unreachable];"###⟩]⟩

def pin70363 : Body :=
  ⟨70363, 70405, 70556, r###"fn residual::<impl at src/residual.rs:96:1: 96:9>::concat(_1: Vec<Reg>) -> Reg {"###, 1, [
    ⟨[r###"_27 = const false;"###, r###"_26 = const false;"###], r###"_2 = Vec::<Reg>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_27 = const true;"###], r###"_3 = <Vec<Reg> as IntoIterator>::into_iter(copy _1) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_4 = move _3;"###], r###"goto -> bb3;"###⟩,
    ⟨[r###"_7 = &mut _4;"###], r###"_6 = <std::vec::IntoIter<Reg> as Iterator>::next(copy _7) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_8 = discriminant(_6);"###], r###"switchInt(move _8) -> [0: bb7, 1: bb6, otherwise: bb5];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_26 = const true;"###, r###"_9 = move ((_6 as Some).0: residual::Reg);"###, r###"_11 = &_9;"###], r###"_10 = Reg::kind(move _11) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_4) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_12 = discriminant((*_10));"###], r###"switchInt(move _12) -> [0: bb11, 1: bb15, 3: bb10, otherwise: bb9];"###⟩,
    ⟨[r###"_18 = &mut _2;"###, r###"_26 = const false;"###, r###"_19 = move _9;"###], r###"_5 = Vec::<Reg>::push(move _18, move _19) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_13 = &(((*_10) as Concat).0: std::vec::Vec<residual::Reg>);"###, r###"_14 = &mut _2;"###], r###"_17 = <Vec<Reg> as Deref>::deref(copy _13) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = Reg::null() -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[], r###"_16 = core::slice::<impl [Reg]>::iter(copy _17) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[], r###"_15 = <std::slice::Iter<'_, Reg> as Iterator>::cloned::<'_, Reg>(move _16) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = <Vec<Reg> as Extend<Reg>>::extend::<Cloned<std::slice::Iter<'_, Reg>>>(move _14, move _15) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy _26) -> [0: bb16, otherwise: bb29];"###⟩,
    ⟨[r###"_26 = const false;"###], r###"goto -> bb3;"###⟩,
    ⟨[r###"_21 = &_2;"###], r###"_20 = Vec::<Reg>::len(move _21) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy _20) -> [0: bb21, 1: bb20, otherwise: bb19];"###⟩,
    ⟨[r###"_27 = const false;"###, r###"_25 = move _2;"###, r###"_24 = RegKind::Concat(move _25);"###], r###"_0 = Reg::wrap(move _24) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[r###"_23 = &mut _2;"###], r###"_22 = Vec::<Reg>::pop(move _23) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = Reg::eps() -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = std::option::Option::<Reg>::unwrap(move _22) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[r###"_27 = const false;"###], r###"goto -> bb28;"###⟩,
    ⟨[], r###"drop(_9) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_26 = const false;"###], r###"drop(_4) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_2) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[r###"_27 = const false;"###], r###"goto -> bb28;"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"drop(_9) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_2) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy _27) -> [0: bb23, otherwise: bb30];"###⟩]⟩

def pin70558 : Body :=
  ⟨70558, 70630, 70812, r###"fn residual::<impl at src/residual.rs:96:1: 96:9>::alt(_1: Vec<Reg>) -> Reg {"###, 1, [
    ⟨[r###"_44 = const false;"###, r###"_45 = const false;"###], r###"_2 = Vec::<Reg>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = <Vec<Reg> as IntoIterator>::into_iter(copy _1) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_4 = move _3;"###], r###"goto -> bb3;"###⟩,
    ⟨[r###"_7 = &mut _4;"###], r###"_6 = <std::vec::IntoIter<Reg> as Iterator>::next(copy _7) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_8 = discriminant(_6);"###], r###"switchInt(move _8) -> [0: bb7, 1: bb6, otherwise: bb5];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_44 = const true;"###, r###"_9 = move ((_6 as Some).0: residual::Reg);"###, r###"_11 = &_9;"###], r###"_10 = Reg::kind(move _11) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_4) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_12 = discriminant((*_10));"###], r###"switchInt(move _12) -> [0: bb14, 4: bb10, otherwise: bb9];"###⟩,
    ⟨[r###"_18 = &mut _2;"###, r###"_44 = const false;"###, r###"_19 = move _9;"###], r###"_5 = Vec::<Reg>::push(move _18, move _19) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_13 = &(((*_10) as Alt).0: std::vec::Vec<residual::Reg>);"###, r###"_14 = &mut _2;"###], r###"_17 = <Vec<Reg> as Deref>::deref(copy _13) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[], r###"_16 = core::slice::<impl [Reg]>::iter(copy _17) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"_15 = <std::slice::Iter<'_, Reg> as Iterator>::cloned::<'_, Reg>(move _16) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = <Vec<Reg> as Extend<Reg>>::extend::<Cloned<std::slice::Iter<'_, Reg>>>(move _14, move _15) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy _44) -> [0: bb15, otherwise: bb35];"###⟩,
    ⟨[r###"_44 = const false;"###], r###"goto -> bb3;"###⟩,
    ⟨[r###"_22 = &_2;"###], r###"_21 = Vec::<Reg>::len(move _22) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[], r###"_20 = HashSet::<Reg>::with_capacity(move _21) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_24 = move _2;"###], r###"_23 = <Vec<Reg> as IntoIterator>::into_iter(move _24) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_25 = move _23;"###], r###"goto -> bb20;"###⟩,
    ⟨[r###"_27 = &mut _25;"###], r###"_26 = <std::vec::IntoIter<Reg> as Iterator>::next(copy _27) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[r###"_28 = discriminant(_26);"###], r###"switchInt(move _28) -> [0: bb23, 1: bb22, otherwise: bb5];"###⟩,
    ⟨[r###"_29 = move ((_26 as Some).0: residual::Reg);"###, r###"_31 = &mut _20;"###], r###"_30 = HashSet::<Reg>::insert(move _31, copy _29) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_25) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_34 = move _20;"###], r###"_33 = <HashSet<Reg> as IntoIterator>::into_iter(move _34) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"_32 = <std::collections::hash_set::IntoIter<Reg> as Iterator>::collect::<Vec<Reg>>(move _33) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[r###"_45 = const true;"###, r###"_37 = &mut _32;"###], r###"_36 = <Vec<Reg> as DerefMut>::deref_mut(move _37) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[], r###"_35 = std::slice::<impl [Reg]>::sort_by::<for<'a, 'b> fn(&'a Reg, &'b Reg) -> std::cmp::Ordering {reg_ord}>(copy _36, reg_ord) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_39 = &_32;"###], r###"_38 = Vec::<Reg>::len(move _39) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy _38) -> [0: bb32, 1: bb31, otherwise: bb30];"###⟩,
    ⟨[r###"_45 = const false;"###, r###"_43 = move _32;"###, r###"_42 = RegKind::Alt(move _43);"###], r###"_0 = Reg::wrap(move _42) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[r###"_41 = &mut _32;"###], r###"_40 = Vec::<Reg>::pop(move _41) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = Reg::null() -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = std::option::Option::<Reg>::unwrap(move _40) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[r###"_45 = const false;"###], r###"return;"###⟩,
    ⟨[], r###"drop(_9) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_32) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy _45) -> [0: bb34, otherwise: bb36];"###⟩]⟩

def pin70814 : Body :=
  ⟨70814, 70833, 70869, r###"fn residual::<impl at src/residual.rs:96:1: 96:9>::then(_1: Reg, _2: Reg) -> Reg {"###, 1, [
    ⟨[], r###"_4 = Box::<[Reg; 2]>::new_uninit() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_5 = copy (_4.0: std::ptr::Unique<std::mem::MaybeUninit<[residual::Reg; 2]>>) as *const std::mem::MaybeUninit<[residual::Reg; 2]> (BoxDerefTransmute);"###, r###"_6 = copy _5 as *const () (PtrToPtr);"###, r###"_7 = copy _6 as usize (Transmute);"###, r###"_8 = Sub(const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_9 = BitAnd(copy _7, copy _8);"###, r###"_10 = Eq(copy _9, const 0_usize);"###], r###"assert(copy _10, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::ALIGN, copy _7) -> [success: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = Reg::concat(move _3) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[r###"_11 = copy _5 as *const () (PtrToPtr);"###, r###"_12 = copy _11 as usize (Transmute);"###, r###"_13 = Ne(const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);"###, r###"_14 = Eq(copy _12, const 0_usize);"###, r###"_15 = BitAnd(copy _14, copy _13);"###, r###"_16 = Not(copy _15);"###], r###"assert(copy _16, "null pointer dereference occurred") -> [success: bb5, unwind unreachable];"###⟩,
    ⟨[r###"(((*_5).1: std::mem::ManuallyDrop<[residual::Reg; 2]>).0: [residual::Reg; 2]) = [copy _1, copy _2];"###], r###"_3 = std::boxed::box_assume_init_into_vec_unsafe::<Reg, 2>(copy _4) -> [return: bb2, unwind unreachable];"###⟩]⟩

def pin70871 : Body :=
  ⟨70871, 70891, 70945, r###"fn residual::<impl at src/residual.rs:96:1: 96:9>::nullable(_1: &Reg) -> bool {"###, 1, [
    ⟨[], r###"_2 = Reg::kind(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_3 = discriminant((*_2));"###], r###"switchInt(move _3) -> [0: bb6, 1: bb5, 2: bb6, 3: bb4, 4: bb3, 5: bb5, otherwise: bb2];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_8 = &(((*_2) as Alt).0: std::vec::Vec<residual::Reg>);"###], r###"_11 = <Vec<Reg> as Deref>::deref(copy _8) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_4 = &(((*_2) as Concat).0: std::vec::Vec<residual::Reg>);"###], r###"_7 = <Vec<Reg> as Deref>::deref(copy _4) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_0 = const true;"###], r###"goto -> bb11;"###⟩,
    ⟨[r###"_0 = const false;"###], r###"goto -> bb11;"###⟩,
    ⟨[], r###"_6 = core::slice::<impl [Reg]>::iter(copy _7) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_5 = &mut _6;"###], r###"_0 = <std::slice::Iter<'_, Reg> as Iterator>::all::<for<'a> fn(&'a Reg) -> bool {Reg::nullable}>(move _5, Reg::nullable) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[], r###"_10 = core::slice::<impl [Reg]>::iter(copy _11) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_9 = &mut _10;"###], r###"_0 = <std::slice::Iter<'_, Reg> as Iterator>::any::<for<'a> fn(&'a Reg) -> bool {Reg::nullable}>(move _9, Reg::nullable) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin71088 : Body :=
  ⟨71088, 71236, 71533, r###"fn reg_ord(_1: &Reg, _2: &Reg) -> std::cmp::Ordering {"###, 1, [
    ⟨[], r###"_6 = Reg::kind(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = Reg::kind(copy _2) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_5 = (move _6, move _7);"###, r###"_3 = copy (_5.0: &residual::RegKind);"###, r###"_4 = copy (_5.1: &residual::RegKind);"###], r###"_10 = rank(copy _3) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_9 = &_10;"###], r###"_12 = rank(copy _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_11 = &_12;"###], r###"_8 = <u8 as Ord>::cmp(move _9, copy _11) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_13 = discriminant(_8);"###], r###"switchInt(move _13) -> [0: bb7, otherwise: bb6];"###⟩,
    ⟨[r###"_0 = copy _8;"###], r###"goto -> bb54;"###⟩,
    ⟨[r###"_14 = (copy _3, copy _4);"###, r###"_80 = no_retag copy (_14.0: &residual::RegKind);"###, r###"_21 = discriminant((*_80));"###], r###"switchInt(move _21) -> [0: bb9, 1: bb10, 2: bb11, 3: bb12, 4: bb13, 5: bb14, otherwise: bb31];"###⟩,
    ⟨[r###"_0 = Equal;"###], r###"goto -> bb54;"###⟩,
    ⟨[r###"_81 = no_retag copy (_14.1: &residual::RegKind);"###, r###"_15 = discriminant((*_81));"###], r###"switchInt(move _15) -> [0: bb19, otherwise: bb8];"###⟩,
    ⟨[r###"_82 = no_retag copy (_14.1: &residual::RegKind);"###, r###"_16 = discriminant((*_82));"###], r###"switchInt(move _16) -> [1: bb19, otherwise: bb8];"###⟩,
    ⟨[r###"_83 = no_retag copy (_14.1: &residual::RegKind);"###, r###"_17 = discriminant((*_83));"###], r###"switchInt(move _17) -> [2: bb18, otherwise: bb8];"###⟩,
    ⟨[r###"_84 = no_retag copy (_14.1: &residual::RegKind);"###, r###"_18 = discriminant((*_84));"###], r###"switchInt(move _18) -> [3: bb17, otherwise: bb8];"###⟩,
    ⟨[r###"_85 = no_retag copy (_14.1: &residual::RegKind);"###, r###"_19 = discriminant((*_85));"###], r###"switchInt(move _19) -> [4: bb16, otherwise: bb8];"###⟩,
    ⟨[r###"_86 = no_retag copy (_14.1: &residual::RegKind);"###, r###"_20 = discriminant((*_86));"###], r###"switchInt(move _20) -> [5: bb15, otherwise: bb8];"###⟩,
    ⟨[r###"_87 = no_retag copy (_14.0: &residual::RegKind);"###, r###"_78 = &(((*_87) as Star).0: residual::Reg);"###, r###"_88 = no_retag copy (_14.1: &residual::RegKind);"###, r###"_79 = &(((*_88) as Star).0: residual::Reg);"###], r###"_0 = reg_ord(copy _78, copy _79) -> [return: bb54, unwind unreachable];"###⟩,
    ⟨[r###"_89 = no_retag copy (_14.0: &residual::RegKind);"###, r###"_52 = &(((*_89) as Alt).0: std::vec::Vec<residual::Reg>);"###, r###"_90 = no_retag copy (_14.1: &residual::RegKind);"###, r###"_53 = &(((*_90) as Alt).0: std::vec::Vec<residual::Reg>);"###], r###"goto -> bb36;"###⟩,
    ⟨[r###"_91 = no_retag copy (_14.0: &residual::RegKind);"###, r###"_52 = &(((*_91) as Concat).0: std::vec::Vec<residual::Reg>);"###, r###"_92 = no_retag copy (_14.1: &residual::RegKind);"###, r###"_53 = &(((*_92) as Concat).0: std::vec::Vec<residual::Reg>);"###], r###"goto -> bb36;"###⟩,
    ⟨[r###"_93 = no_retag copy (_14.0: &residual::RegKind);"###, r###"_22 = &(((*_93) as Atom).0: charset::CharSet);"###, r###"_94 = no_retag copy (_14.1: &residual::RegKind);"###, r###"_23 = &(((*_94) as Atom).0: charset::CharSet);"###], r###"_24 = CharSet::intervals(copy _22) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Equal;"###], r###"goto -> bb54;"###⟩,
    ⟨[], r###"_25 = CharSet::intervals(copy _23) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[r###"_28 = PtrMetadata(copy _24);"###, r###"_27 = &_28;"###, r###"_30 = PtrMetadata(copy _25);"###, r###"_29 = &_30;"###], r###"_26 = <usize as Ord>::cmp(move _27, copy _29) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[r###"_31 = discriminant(_26);"###], r###"switchInt(move _31) -> [0: bb24, otherwise: bb23];"###⟩,
    ⟨[r###"_0 = copy _26;"###], r###"goto -> bb54;"###⟩,
    ⟨[], r###"_34 = core::slice::<impl [Interval]>::iter(copy _24) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"_35 = core::slice::<impl [Interval]>::iter(copy _25) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[], r###"_33 = <std::slice::Iter<'_, Interval> as Iterator>::zip::<std::slice::Iter<'_, Interval>>(move _34, move _35) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[], r###"_32 = <Zip<std::slice::Iter<'_, Interval>, std::slice::Iter<'_, Interval>> as IntoIterator>::into_iter(move _33) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_36 = move _32;"###], r###"goto -> bb29;"###⟩,
    ⟨[r###"_38 = &mut _36;"###], r###"_37 = <Zip<std::slice::Iter<'_, Interval>, std::slice::Iter<'_, Interval>> as Iterator>::next(copy _38) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[r###"_39 = discriminant(_37);"###], r###"switchInt(move _39) -> [0: bb33, 1: bb32, otherwise: bb31];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_40 = copy (((_37 as Some).0: (&charset::Interval, &charset::Interval)).0: &charset::Interval);"###, r###"_41 = copy (((_37 as Some).0: (&charset::Interval, &charset::Interval)).1: &charset::Interval);"###, r###"_45 = copy ((*_40).0: u32);"###, r###"_46 = copy ((*_40).1: u32);"###, r###"_44 = (move _45, move _46);"###, r###"_43 = &_44;"###, r###"_49 = copy ((*_41).0: u32);"###, r###"_50 = copy ((*_41).1: u32);"###, r###"_48 = (move _49, move _50);"###, r###"_47 = &_48;"###], r###"_42 = <(u32, u32) as Ord>::cmp(move _43, copy _47) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Equal;"###], r###"goto -> bb54;"###⟩,
    ⟨[r###"_51 = discriminant(_42);"###], r###"switchInt(move _51) -> [0: bb29, otherwise: bb35];"###⟩,
    ⟨[r###"_0 = copy _42;"###], r###"goto -> bb54;"###⟩,
    ⟨[r###"_57 = copy _52;"###], r###"_56 = Vec::<Reg>::len(move _57) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[r###"_55 = &_56;"###, r###"_60 = copy _53;"###], r###"_59 = Vec::<Reg>::len(move _60) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨[r###"_58 = &_59;"###], r###"_54 = <usize as Ord>::cmp(move _55, copy _58) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨[r###"_61 = discriminant(_54);"###], r###"switchInt(move _61) -> [0: bb41, otherwise: bb40];"###⟩,
    ⟨[r###"_0 = copy _54;"###], r###"goto -> bb54;"###⟩,
    ⟨[r###"_66 = copy _52;"###], r###"_65 = <Vec<Reg> as Deref>::deref(move _66) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨[], r###"_64 = core::slice::<impl [Reg]>::iter(copy _65) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[r###"_69 = copy _53;"###], r###"_68 = <Vec<Reg> as Deref>::deref(move _69) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨[], r###"_67 = core::slice::<impl [Reg]>::iter(copy _68) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[], r###"_63 = <std::slice::Iter<'_, Reg> as Iterator>::zip::<std::slice::Iter<'_, Reg>>(move _64, move _67) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"_62 = <Zip<std::slice::Iter<'_, Reg>, std::slice::Iter<'_, Reg>> as IntoIterator>::into_iter(move _63) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨[r###"_70 = move _62;"###], r###"goto -> bb48;"###⟩,
    ⟨[r###"_72 = &mut _70;"###], r###"_71 = <Zip<std::slice::Iter<'_, Reg>, std::slice::Iter<'_, Reg>> as Iterator>::next(copy _72) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨[r###"_73 = discriminant(_71);"###], r###"switchInt(move _73) -> [0: bb51, 1: bb50, otherwise: bb31];"###⟩,
    ⟨[r###"_74 = copy (((_71 as Some).0: (&residual::Reg, &residual::Reg)).0: &residual::Reg);"###, r###"_75 = copy (((_71 as Some).0: (&residual::Reg, &residual::Reg)).1: &residual::Reg);"###], r###"_76 = reg_ord(copy _74, copy _75) -> [return: bb52, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Equal;"###], r###"goto -> bb54;"###⟩,
    ⟨[r###"_77 = discriminant(_76);"###], r###"switchInt(move _77) -> [0: bb48, otherwise: bb53];"###⟩,
    ⟨[r###"_0 = copy _76;"###], r###"goto -> bb54;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin71535 : Body :=
  ⟨71535, 71540, 71582, r###"fn rank(_1: &RegKind) -> u8 {"###, 1, [
    ⟨[r###"_2 = discriminant((*_1));"###], r###"switchInt(move _2) -> [0: bb7, 1: bb6, 2: bb5, 3: bb4, 4: bb3, 5: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_0 = const 5_u8;"###], r###"goto -> bb8;"###⟩,
    ⟨[r###"_0 = const 4_u8;"###], r###"goto -> bb8;"###⟩,
    ⟨[r###"_0 = const 3_u8;"###], r###"goto -> bb8;"###⟩,
    ⟨[r###"_0 = const 2_u8;"###], r###"goto -> bb8;"###⟩,
    ⟨[r###"_0 = const 1_u8;"###], r###"goto -> bb8;"###⟩,
    ⟨[r###"_0 = const 0_u8;"###], r###"goto -> bb8;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin71584 : Body :=
  ⟨71584, 71643, 71779, r###"fn from_expr(_1: &Expr) -> Reg {"###, 1, [
    ⟨[r###"_2 = &((*_1).0: ast::ExprKind);"###, r###"_3 = discriminant((*_2));"###], r###"switchInt(move _3) -> [0: bb7, 1: bb6, 2: bb5, 3: bb4, 4: bb3, 5: bb2, 6: bb7, 7: bb7, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_21 = &(((*_2) as Repeat).0: std::boxed::Box<ast::Expr>);"###, r###"_22 = &(((*_2) as Repeat).1: usize);"###, r###"_23 = &(((*_2) as Repeat).2: std::option::Option<usize>);"###, r###"_28 = no_retag copy (*_21);"###, r###"_29 = copy (_28.0: std::ptr::Unique<ast::Expr>) as *const ast::Expr (BoxDerefTransmute);"###, r###"_30 = copy _29 as *const () (PtrToPtr);"###, r###"_31 = copy _30 as usize (Transmute);"###, r###"_32 = Sub(const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_33 = BitAnd(copy _31, copy _32);"###, r###"_34 = Eq(copy _33, const 0_usize);"###], r###"assert(copy _34, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, copy _31) -> [success: bb26, unwind unreachable];"###⟩,
    ⟨[r###"_15 = &(((*_2) as Alt).0: std::vec::Vec<ast::Expr>);"###], r###"_16 = Vec::<Expr>::is_empty(copy _15) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_9 = &(((*_2) as Concat).0: std::vec::Vec<ast::Expr>);"###], r###"_10 = Vec::<Expr>::is_empty(copy _9) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_7 = &(((*_2) as CharSet).0: charset::CharSet);"###], r###"_8 = <CharSet as Clone>::clone(copy _7) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_4 = &(((*_2) as Literal).0: char);"###, r###"_6 = copy (*_4);"###], r###"_5 = CharSet::singleton(move _6) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = Reg::eps() -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = Reg::atom(move _5) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = Reg::atom(move _8) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _10) -> [0: bb12, otherwise: bb11];"###⟩,
    ⟨[], r###"_0 = Reg::eps() -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = <Vec<Expr> as Deref>::deref(copy _9) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[], r###"_13 = core::slice::<impl [Expr]>::iter(copy _14) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"_12 = <std::slice::Iter<'_, Expr> as Iterator>::map::<Reg, for<'a> fn(&'a Expr) -> Reg {from_expr}>(move _13, from_expr) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = <std::iter::Map<std::slice::Iter<'_, Expr>, for<'a> fn(&'a Expr) -> Reg {from_expr}> as Iterator>::collect::<Vec<Reg>>(move _12) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = Reg::concat(move _11) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _16) -> [0: bb19, otherwise: bb18];"###⟩,
    ⟨[], r###"_0 = Reg::null() -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"_20 = <Vec<Expr> as Deref>::deref(copy _15) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[], r###"_19 = core::slice::<impl [Expr]>::iter(copy _20) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[], r###"_18 = <std::slice::Iter<'_, Expr> as Iterator>::map::<Reg, for<'a> fn(&'a Expr) -> Reg {from_expr}>(move _19, from_expr) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[], r###"_17 = <std::iter::Map<std::slice::Iter<'_, Expr>, for<'a> fn(&'a Expr) -> Reg {from_expr}> as Iterator>::collect::<Vec<Reg>>(move _18) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = Reg::alt(move _17) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_26 = copy (*_22);"###, r###"_27 = copy (*_23);"###], r###"_0 = expand_repeat(move _24, move _26, move _27) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[r###"_35 = copy _29 as *const () (PtrToPtr);"###, r###"_36 = copy _35 as usize (Transmute);"###, r###"_37 = Eq(copy _36, const 0_usize);"###, r###"_38 = BitAnd(copy _37, const true);"###, r###"_39 = Not(copy _38);"###], r###"assert(copy _39, "null reference produced") -> [success: bb27, unwind unreachable];"###⟩,
    ⟨[r###"_25 = &(*_29);"###], r###"_24 = from_expr(move _25) -> [return: bb24, unwind unreachable];"###⟩]⟩

def pin71781 : Body :=
  ⟨71781, 71846, 71995, r###"fn expand_repeat(_1: Reg, _2: usize, _3: std::option::Option<usize>) -> Reg {"###, 1, [
    ⟨[r###"_38 = const false;"###, r###"_38 = const true;"###], r###"_5 = core::num::<impl usize>::saturating_add(copy _2, const 1_usize) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = Vec::<Reg>::with_capacity(move _5) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_7 = std::ops::Range::<usize> { start: const 0_usize, end: copy _2 };"###], r###"_6 = <std::ops::Range<usize> as IntoIterator>::into_iter(move _7) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_8 = move _6;"###], r###"goto -> bb4;"###⟩,
    ⟨[r###"_10 = &mut _8;"###], r###"_9 = <std::ops::Range<usize> as Iterator>::next(copy _10) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_11 = discriminant(_9);"###], r###"switchInt(move _11) -> [0: bb8, 1: bb7, otherwise: bb6];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_13 = &mut _4;"###, r###"_15 = &_1;"###], r###"_14 = <Reg as Clone>::clone(move _15) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_16 = discriminant(_3);"###], r###"switchInt(move _16) -> [0: bb11, 1: bb10, otherwise: bb6];"###⟩,
    ⟨[], r###"_12 = Vec::<Reg>::push(move _13, move _14) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_22 = copy ((_3 as Some).0: usize);"###, r###"_24 = std::ops::Range::<usize> { start: copy _2, end: copy _22 };"###], r###"_23 = <std::ops::Range<usize> as IntoIterator>::into_iter(move _24) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_18 = &mut _4;"###, r###"_38 = const false;"###, r###"_20 = move _1;"###], r###"_19 = Reg::star(move _20) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"_17 = Vec::<Reg>::push(move _18, move _19) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_21 = move _4;"###], r###"_0 = Reg::concat(move _21) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_25 = move _23;"###], r###"goto -> bb15;"###⟩,
    ⟨[r###"_27 = &mut _25;"###], r###"_26 = <std::ops::Range<usize> as Iterator>::next(copy _27) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_28 = discriminant(_26);"###], r###"switchInt(move _28) -> [0: bb18, 1: bb17, otherwise: bb6];"###⟩,
    ⟨[r###"_30 = &mut _4;"###], r###"_33 = Box::<[Reg; 2]>::new_uninit() -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_37 = move _4;"###], r###"_0 = Reg::concat(move _37) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[], r###"_34 = Reg::eps() -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_36 = &_1;"###], r###"_35 = <Reg as Clone>::clone(move _36) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[r###"_39 = copy (_33.0: std::ptr::Unique<std::mem::MaybeUninit<[residual::Reg; 2]>>) as *const std::mem::MaybeUninit<[residual::Reg; 2]> (BoxDerefTransmute);"###, r###"_40 = copy _39 as *const () (PtrToPtr);"###, r###"_41 = copy _40 as usize (Transmute);"###, r###"_42 = Sub(const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_43 = BitAnd(copy _41, copy _42);"###, r###"_44 = Eq(copy _43, const 0_usize);"###], r###"assert(copy _44, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::ALIGN, copy _41) -> [success: bb27, unwind unreachable];"###⟩,
    ⟨[], r###"_31 = Reg::alt(move _32) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[], r###"_29 = Vec::<Reg>::push(move _30, move _31) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy _38) -> [0: bb25, otherwise: bb26];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"drop(_1) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_45 = copy _39 as *const () (PtrToPtr);"###, r###"_46 = copy _45 as usize (Transmute);"###, r###"_47 = Ne(const <std::mem::MaybeUninit<[residual::Reg; 2]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);"###, r###"_48 = Eq(copy _46, const 0_usize);"###, r###"_49 = BitAnd(copy _48, copy _47);"###, r###"_50 = Not(copy _49);"###], r###"assert(copy _50, "null pointer dereference occurred") -> [success: bb28, unwind unreachable];"###⟩,
    ⟨[r###"(((*_39).1: std::mem::ManuallyDrop<[residual::Reg; 2]>).0: [residual::Reg; 2]) = [move _34, move _35];"###], r###"_32 = std::boxed::box_assume_init_into_vec_unsafe::<Reg, 2>(copy _33) -> [return: bb22, unwind unreachable];"###⟩]⟩

def pin72189 : Body :=
  ⟨72189, 72192, 72196, r###"fn LinearForm(_1: Vec<Reg>) -> LinearForm {"###, 2, [
    ⟨[r###"_0 = LinearForm(move _1);"###], r###"return;"###⟩]⟩

def pin72199 : Body :=
  ⟨72199, 72202, 72206, r###"fn LinearForm(_1: Vec<Reg>) -> LinearForm {"###, 2, [
    ⟨[r###"_0 = LinearForm(move _1);"###], r###"return;"###⟩]⟩

def pin72208 : Body :=
  ⟨72208, 72211, 72215, r###"fn RawForm::Leaf(_1: Reg) -> RawForm {"###, 2, [
    ⟨[r###"_0 = RawForm::Leaf(move _1);"###], r###"return;"###⟩]⟩

def pin72218 : Body :=
  ⟨72218, 72221, 72225, r###"fn RawForm::Leaf(_1: Reg) -> RawForm {"###, 2, [
    ⟨[r###"_0 = RawForm::Leaf(move _1);"###], r###"return;"###⟩]⟩

def pin72227 : Body :=
  ⟨72227, 72230, 72234, r###"fn RawForm::Union(_1: Rc<RawForm>, _2: Rc<RawForm>) -> RawForm {"###, 2, [
    ⟨[r###"_0 = RawForm::Union(move _1, move _2);"###], r###"return;"###⟩]⟩

def pin72237 : Body :=
  ⟨72237, 72240, 72244, r###"fn RawForm::Union(_1: Rc<RawForm>, _2: Rc<RawForm>) -> RawForm {"###, 2, [
    ⟨[r###"_0 = RawForm::Union(move _1, move _2);"###], r###"return;"###⟩]⟩

def pin72246 : Body :=
  ⟨72246, 72249, 72253, r###"fn RawForm::UnionMany(_1: Rc<Vec<RawForm>>) -> RawForm {"###, 2, [
    ⟨[r###"_0 = RawForm::UnionMany(move _1);"###], r###"return;"###⟩]⟩

def pin72256 : Body :=
  ⟨72256, 72259, 72263, r###"fn RawForm::UnionMany(_1: Rc<Vec<RawForm>>) -> RawForm {"###, 2, [
    ⟨[r###"_0 = RawForm::UnionMany(move _1);"###], r###"return;"###⟩]⟩

def pin72265 : Body :=
  ⟨72265, 72268, 72272, r###"fn RawForm::ThenAll(_1: Rc<RawForm>, _2: Reg) -> RawForm {"###, 2, [
    ⟨[r###"_0 = RawForm::ThenAll(move _1, move _2);"###], r###"return;"###⟩]⟩

def pin72275 : Body :=
  ⟨72275, 72278, 72282, r###"fn RawForm::ThenAll(_1: Rc<RawForm>, _2: Reg) -> RawForm {"###, 2, [
    ⟨[r###"_0 = RawForm::ThenAll(move _1, move _2);"###], r###"return;"###⟩]⟩

def pin72436 : Body :=
  ⟨72436, 72439, 72443, r###"fn RegKind::Atom(_1: CharSet) -> RegKind {"###, 2, [
    ⟨[r###"_0 = RegKind::Atom(move _1);"###], r###"return;"###⟩]⟩

def pin72446 : Body :=
  ⟨72446, 72449, 72453, r###"fn RegKind::Atom(_1: CharSet) -> RegKind {"###, 2, [
    ⟨[r###"_0 = RegKind::Atom(move _1);"###], r###"return;"###⟩]⟩

def pin72455 : Body :=
  ⟨72455, 72458, 72462, r###"fn RegKind::Concat(_1: Vec<Reg>) -> RegKind {"###, 2, [
    ⟨[r###"_0 = RegKind::Concat(move _1);"###], r###"return;"###⟩]⟩

def pin72465 : Body :=
  ⟨72465, 72468, 72472, r###"fn RegKind::Concat(_1: Vec<Reg>) -> RegKind {"###, 2, [
    ⟨[r###"_0 = RegKind::Concat(move _1);"###], r###"return;"###⟩]⟩

def pin72474 : Body :=
  ⟨72474, 72477, 72481, r###"fn RegKind::Alt(_1: Vec<Reg>) -> RegKind {"###, 2, [
    ⟨[r###"_0 = RegKind::Alt(move _1);"###], r###"return;"###⟩]⟩

def pin72484 : Body :=
  ⟨72484, 72487, 72491, r###"fn RegKind::Alt(_1: Vec<Reg>) -> RegKind {"###, 2, [
    ⟨[r###"_0 = RegKind::Alt(move _1);"###], r###"return;"###⟩]⟩

def pin72493 : Body :=
  ⟨72493, 72496, 72500, r###"fn RegKind::Star(_1: Reg) -> RegKind {"###, 2, [
    ⟨[r###"_0 = RegKind::Star(move _1);"###], r###"return;"###⟩]⟩

def pin72503 : Body :=
  ⟨72503, 72506, 72510, r###"fn RegKind::Star(_1: Reg) -> RegKind {"###, 2, [
    ⟨[r###"_0 = RegKind::Star(move _1);"###], r###"return;"###⟩]⟩

def pin72512 : Body :=
  ⟨72512, 72515, 72519, r###"fn Reg(_1: Rc<(RegKind, u64)>) -> Reg {"###, 2, [
    ⟨[r###"_0 = Reg(move _1);"###], r###"return;"###⟩]⟩

def pin72522 : Body :=
  ⟨72522, 72525, 72529, r###"fn Reg(_1: Rc<(RegKind, u64)>) -> Reg {"###, 2, [
    ⟨[r###"_0 = Reg(move _1);"###], r###"return;"###⟩]⟩

def pinBodies : List Body := [
  pin4681,
  pin4693,
  pin4715,
  pin5218,
  pin5232,
  pin7007,
  pin7137,
  pin7145,
  pin7159,
  pin7173,
  pin7452,
  pin7475,
  pin23196,
  pin23204,
  pin23218,
  pin23264,
  pin23318,
  pin23336,
  pin23352,
  pin23366,
  pin23471,
  pin23486,
  pin23566,
  pin23666,
  pin23675,
  pin23738,
  pin23825,
  pin23990,
  pin24065,
  pin24158,
  pin24213,
  pin24622,
  pin24906,
  pin24927,
  pin24979,
  pin26962,
  pin26976,
  pin27078,
  pin27095,
  pin27172,
  pin27274,
  pin28014,
  pin28116,
  pin28328,
  pin28916,
  pin28950,
  pin29254,
  pin29272,
  pin36294,
  pin36702,
  pin38625,
  pin38633,
  pin38648,
  pin38750,
  pin38767,
  pin38844,
  pin38946,
  pin46677,
  pin46685,
  pin46699,
  pin50493,
  pin50501,
  pin50515,
  pin50974,
  pin51037,
  pin51289,
  pin58594,
  pin58602,
  pin58616,
  pin69602,
  pin69824,
  pin69976,
  pin70037,
  pin70067,
  pin70110,
  pin70134,
  pin70195,
  pin70212,
  pin70239,
  pin70253,
  pin70267,
  pin70311,
  pin70363,
  pin70558,
  pin70814,
  pin70871,
  pin71088,
  pin71535,
  pin71584,
  pin71781,
  pin72189,
  pin72199,
  pin72208,
  pin72218,
  pin72227,
  pin72237,
  pin72246,
  pin72256,
  pin72265,
  pin72275,
  pin72436,
  pin72446,
  pin72455,
  pin72465,
  pin72474,
  pin72484,
  pin72493,
  pin72503,
  pin72512,
  pin72522]


end RegexRel.SourceMatch.BuiltinPin
