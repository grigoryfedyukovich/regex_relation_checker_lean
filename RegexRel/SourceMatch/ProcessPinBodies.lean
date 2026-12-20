module

public import RegexRel.SourceMatch.ProcessPinSpec

/-! Each entry records the MIR signature and the ordered statements and terminator of every basic block. -/

@[expose] public section
namespace RegexRel.SourceMatch.ProcessPin

open PublicPin (Body)

set_option maxRecDepth 4096

def pin5478 : Body :=
  ⟨5478, 5484, 5516, r###"fn analysis::_::<impl at src/analysis.rs:15:45: 15:54>::serialize(_1: &Query, _2: __S) -> Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> {"###, 1, [
    ⟨[r###"_3 = discriminant((*_1));"###], r###"switchInt(move _3) -> [0: bb6, 1: bb5, 2: bb4, 3: bb3, 4: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[], r###"_0 = <__S as analysis::_::_serde::Serializer>::serialize_unit_variant(copy _2, const "Query", const 4_u32, const "match") -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = <__S as analysis::_::_serde::Serializer>::serialize_unit_variant(copy _2, const "Query", const 3_u32, const "equivalent") -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = <__S as analysis::_::_serde::Serializer>::serialize_unit_variant(copy _2, const "Query", const 2_u32, const "includes") -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = <__S as analysis::_::_serde::Serializer>::serialize_unit_variant(copy _2, const "Query", const 1_u32, const "overlap") -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = <__S as analysis::_::_serde::Serializer>::serialize_unit_variant(copy _2, const "Query", const 0_u32, const "empty") -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin52992 : Body :=
  ⟨52992, 52998, 53018, r###"fn parser::_::<impl at src/parser.rs:7:45: 7:54>::serialize(_1: &FrontendErrorKind, _2: __S) -> Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> {"###, 1, [
    ⟨[r###"_3 = discriminant((*_1));"###], r###"switchInt(move _3) -> [0: bb3, 1: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[], r###"_0 = <__S as analysis::_::_serde::Serializer>::serialize_unit_variant(copy _2, const "FrontendErrorKind", const 1_u32, const "unsupported") -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = <__S as analysis::_::_serde::Serializer>::serialize_unit_variant(copy _2, const "FrontendErrorKind", const 0_u32, const "syntax") -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin53264 : Body :=
  ⟨53264, 53380, 53547, r###"fn parser::_::<impl at src/parser.rs:14:31: 14:40>::serialize(_1: &FrontendError, _2: __S) -> Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> {"###, 1, [
    ⟨[r###"_11 = const false as usize (IntToInt);"###, r###"_12 = AddWithOverflow(copy _11, const 1_usize);"###], r###"assert(!move (_12.1: bool), "attempt to compute `{} + {}`, which would overflow", move _11, const 1_usize) -> [success: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_10 = move (_12.0: usize);"###, r###"_13 = AddWithOverflow(copy _10, const 1_usize);"###], r###"assert(!move (_13.1: bool), "attempt to compute `{} + {}`, which would overflow", move _10, const 1_usize) -> [success: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move (_13.0: usize);"###, r###"_14 = AddWithOverflow(copy _9, const 1_usize);"###], r###"assert(!move (_14.1: bool), "attempt to compute `{} + {}`, which would overflow", move _9, const 1_usize) -> [success: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_8 = move (_14.0: usize);"###, r###"_15 = AddWithOverflow(copy _8, const 1_usize);"###], r###"assert(!move (_15.1: bool), "attempt to compute `{} + {}`, which would overflow", move _8, const 1_usize) -> [success: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_7 = move (_15.0: usize);"###, r###"_16 = AddWithOverflow(copy _7, const 1_usize);"###], r###"assert(!move (_16.1: bool), "attempt to compute `{} + {}`, which would overflow", move _7, const 1_usize) -> [success: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move (_16.0: usize);"###], r###"_5 = <__S as analysis::_::_serde::Serializer>::serialize_struct(copy _2, const "FrontendError", move _6) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = <Result<<__S as analysis::_::_serde::Serializer>::SerializeStruct, <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _5) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_17 = discriminant(_4);"###], r###"switchInt(move _17) -> [0: bb9, 1: bb10, otherwise: bb8];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_19 = move ((_4 as Continue).0: <__S as analysis::_::_serde::Serializer>::SerializeStruct);"###, r###"_3 = move _19;"###, r###"_22 = &mut _3;"###, r###"_23 = &((*_1).0: parser::FrontendErrorKind);"###], r###"_21 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<FrontendErrorKind>(copy _22, const "kind", copy _23) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_18 = move ((_4 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _18) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[], r###"_20 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _21) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_24 = discriminant(_20);"###], r###"switchInt(move _24) -> [0: bb13, 1: bb14, otherwise: bb8];"###⟩,
    ⟨[r###"_28 = &mut _3;"###, r###"_29 = &((*_1).1: std::string::String);"###], r###"_27 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::string::String>(copy _28, const "message", copy _29) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_25 = move ((_20 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _25) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"_26 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _27) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_30 = discriminant(_26);"###], r###"switchInt(move _30) -> [0: bb17, 1: bb18, otherwise: bb8];"###⟩,
    ⟨[r###"_34 = &mut _3;"###, r###"_35 = &((*_1).2: usize);"###], r###"_33 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<usize>(copy _34, const "span_start", copy _35) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_31 = move ((_26 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _31) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"_32 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _33) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_36 = discriminant(_32);"###], r###"switchInt(move _36) -> [0: bb21, 1: bb22, otherwise: bb8];"###⟩,
    ⟨[r###"_40 = &mut _3;"###, r###"_41 = &((*_1).3: usize);"###], r###"_39 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<usize>(copy _40, const "span_end", copy _41) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_37 = move ((_32 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _37) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"_38 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _39) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_42 = discriminant(_38);"###], r###"switchInt(move _42) -> [0: bb25, 1: bb26, otherwise: bb8];"###⟩,
    ⟨[r###"_46 = &mut _3;"###, r###"_47 = &((*_1).4: std::option::Option<std::string::String>);"###], r###"_45 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::option::Option<std::string::String>>(copy _46, const "hint", copy _47) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[r###"_43 = move ((_38 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _43) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"_44 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _45) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_48 = discriminant(_44);"###], r###"switchInt(move _48) -> [0: bb29, 1: bb30, otherwise: bb8];"###⟩,
    ⟨[r###"_50 = move _3;"###], r###"_0 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::end(move _50) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[r###"_49 = move ((_44 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _49) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin64115 : Body :=
  ⟨64115, 64121, 64149, r###"fn report::_::<impl at src/report.rs:13:45: 13:54>::serialize(_1: &Verdict, _2: __S) -> Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> {"###, 1, [
    ⟨[r###"_3 = discriminant((*_1));"###], r###"switchInt(move _3) -> [0: bb5, 1: bb4, 2: bb3, 3: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[], r###"_0 = <__S as analysis::_::_serde::Serializer>::serialize_unit_variant(copy _2, const "Verdict", const 3_u32, const "UNSUPPORTED") -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = <__S as analysis::_::_serde::Serializer>::serialize_unit_variant(copy _2, const "Verdict", const 2_u32, const "UNKNOWN") -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = <__S as analysis::_::_serde::Serializer>::serialize_unit_variant(copy _2, const "Verdict", const 1_u32, const "NO") -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = <__S as analysis::_::_serde::Serializer>::serialize_unit_variant(copy _2, const "Verdict", const 0_u32, const "YES") -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin64171 : Body :=
  ⟨64171, 64176, 64208, r###"fn report::<impl at src/report.rs:22:1: 22:13>::as_str(_1: Verdict) -> &str {"###, 1, [
    ⟨[r###"_2 = discriminant(_1);"###], r###"switchInt(move _2) -> [0: bb5, 1: bb4, 2: bb3, 3: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_0 = const "UNSUPPORTED";"###], r###"goto -> bb6;"###⟩,
    ⟨[r###"_0 = const "UNKNOWN";"###], r###"goto -> bb6;"###⟩,
    ⟨[r###"_0 = const "NO";"###], r###"goto -> bb6;"###⟩,
    ⟨[r###"_0 = const "YES";"###], r###"goto -> bb6;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin64308 : Body :=
  ⟨64308, 64388, 64503, r###"fn report::_::<impl at src/report.rs:33:24: 33:33>::serialize(_1: &Witness, _2: __S) -> Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> {"###, 1, [
    ⟨[r###"_9 = const false as usize (IntToInt);"###, r###"_10 = AddWithOverflow(copy _9, const 1_usize);"###], r###"assert(!move (_10.1: bool), "attempt to compute `{} + {}`, which would overflow", move _9, const 1_usize) -> [success: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_8 = move (_10.0: usize);"###, r###"_11 = AddWithOverflow(copy _8, const 1_usize);"###], r###"assert(!move (_11.1: bool), "attempt to compute `{} + {}`, which would overflow", move _8, const 1_usize) -> [success: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_7 = move (_11.0: usize);"###, r###"_12 = AddWithOverflow(copy _7, const 1_usize);"###], r###"assert(!move (_12.1: bool), "attempt to compute `{} + {}`, which would overflow", move _7, const 1_usize) -> [success: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move (_12.0: usize);"###], r###"_5 = <__S as analysis::_::_serde::Serializer>::serialize_struct(copy _2, const "Witness", move _6) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = <Result<<__S as analysis::_::_serde::Serializer>::SerializeStruct, <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _5) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_13 = discriminant(_4);"###], r###"switchInt(move _13) -> [0: bb7, 1: bb8, otherwise: bb6];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_15 = move ((_4 as Continue).0: <__S as analysis::_::_serde::Serializer>::SerializeStruct);"###, r###"_3 = move _15;"###, r###"_18 = &mut _3;"###, r###"_19 = &((*_1).0: std::string::String);"###], r###"_17 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::string::String>(copy _18, const "value", copy _19) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_14 = move ((_4 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _14) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[], r###"_16 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _17) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_20 = discriminant(_16);"###], r###"switchInt(move _20) -> [0: bb11, 1: bb12, otherwise: bb6];"###⟩,
    ⟨[r###"_24 = &mut _3;"###, r###"_25 = &((*_1).1: std::string::String);"###], r###"_23 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::string::String>(copy _24, const "relation", copy _25) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_21 = move ((_16 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _21) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[], r###"_22 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _23) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_26 = discriminant(_22);"###], r###"switchInt(move _26) -> [0: bb15, 1: bb16, otherwise: bb6];"###⟩,
    ⟨[r###"_30 = &mut _3;"###, r###"_31 = &((*_1).2: usize);"###], r###"_29 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<usize>(copy _30, const "codepoints", copy _31) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_27 = move ((_22 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _27) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[], r###"_28 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _29) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_32 = discriminant(_28);"###], r###"switchInt(move _32) -> [0: bb19, 1: bb20, otherwise: bb6];"###⟩,
    ⟨[r###"_34 = move _3;"###], r###"_0 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::end(move _34) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[r###"_33 = move ((_28 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _33) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin64676 : Body :=
  ⟨64676, 64832, 65093, r###"fn report::_::<impl at src/report.rs:51:24: 51:33>::serialize(_1: &Diagnostic, _2: __S) -> Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> {"###, 1, [
    ⟨[r###"_11 = const false as usize (IntToInt);"###, r###"_12 = AddWithOverflow(copy _11, const 1_usize);"###], r###"assert(!move (_12.1: bool), "attempt to compute `{} + {}`, which would overflow", move _11, const 1_usize) -> [success: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_10 = move (_12.0: usize);"###, r###"_13 = AddWithOverflow(copy _10, const 1_usize);"###], r###"assert(!move (_13.1: bool), "attempt to compute `{} + {}`, which would overflow", move _10, const 1_usize) -> [success: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move (_13.0: usize);"###, r###"_16 = &((*_1).2: std::option::Option<std::string::String>);"###], r###"_15 = std::option::Option::<std::string::String>::is_none(copy _16) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _15) -> [0: bb5, otherwise: bb4];"###⟩,
    ⟨[r###"_14 = const 0_usize;"###], r###"goto -> bb6;"###⟩,
    ⟨[r###"_14 = const 1_usize;"###], r###"goto -> bb6;"###⟩,
    ⟨[r###"_17 = AddWithOverflow(copy _9, copy _14);"###], r###"assert(!move (_17.1: bool), "attempt to compute `{} + {}`, which would overflow", move _9, move _14) -> [success: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_8 = move (_17.0: usize);"###, r###"_20 = &((*_1).3: std::option::Option<parser::FrontendError>);"###], r###"_19 = std::option::Option::<FrontendError>::is_none(copy _20) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _19) -> [0: bb10, otherwise: bb9];"###⟩,
    ⟨[r###"_18 = const 0_usize;"###], r###"goto -> bb11;"###⟩,
    ⟨[r###"_18 = const 1_usize;"###], r###"goto -> bb11;"###⟩,
    ⟨[r###"_21 = AddWithOverflow(copy _8, copy _18);"###], r###"assert(!move (_21.1: bool), "attempt to compute `{} + {}`, which would overflow", move _8, move _18) -> [success: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_7 = move (_21.0: usize);"###, r###"_22 = AddWithOverflow(copy _7, const 1_usize);"###], r###"assert(!move (_22.1: bool), "attempt to compute `{} + {}`, which would overflow", move _7, const 1_usize) -> [success: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move (_22.0: usize);"###], r###"_5 = <__S as analysis::_::_serde::Serializer>::serialize_struct(copy _2, const "Diagnostic", move _6) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = <Result<<__S as analysis::_::_serde::Serializer>::SerializeStruct, <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _5) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_23 = discriminant(_4);"###], r###"switchInt(move _23) -> [0: bb17, 1: bb18, otherwise: bb16];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_25 = move ((_4 as Continue).0: <__S as analysis::_::_serde::Serializer>::SerializeStruct);"###, r###"_3 = move _25;"###, r###"_28 = &mut _3;"###, r###"_29 = &((*_1).0: std::string::String);"###], r###"_27 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::string::String>(copy _28, const "id", copy _29) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_24 = move ((_4 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _24) -> [return: bb52, unwind unreachable];"###⟩,
    ⟨[], r###"_26 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _27) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_30 = discriminant(_26);"###], r###"switchInt(move _30) -> [0: bb21, 1: bb22, otherwise: bb16];"###⟩,
    ⟨[r###"_34 = &mut _3;"###, r###"_35 = &((*_1).1: std::string::String);"###], r###"_33 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::string::String>(copy _34, const "message", copy _35) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_31 = move ((_26 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _31) -> [return: bb51, unwind unreachable];"###⟩,
    ⟨[], r###"_32 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _33) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_36 = discriminant(_32);"###], r###"switchInt(move _36) -> [0: bb25, 1: bb26, otherwise: bb16];"###⟩,
    ⟨[r###"_39 = &((*_1).2: std::option::Option<std::string::String>);"###], r###"_38 = std::option::Option::<std::string::String>::is_none(copy _39) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[r###"_37 = move ((_32 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _37) -> [return: bb51, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _38) -> [0: bb29, otherwise: bb28];"###⟩,
    ⟨[r###"_48 = &mut _3;"###], r###"_47 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::skip_field(copy _48, const "input") -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[r###"_42 = &mut _3;"###, r###"_43 = &((*_1).2: std::option::Option<std::string::String>);"###], r###"_41 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::option::Option<std::string::String>>(copy _42, const "input", copy _43) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[], r###"_40 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _41) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[r###"_44 = discriminant(_40);"###], r###"switchInt(move _44) -> [0: bb36, 1: bb32, otherwise: bb16];"###⟩,
    ⟨[r###"_45 = move ((_40 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _45) -> [return: bb51, unwind unreachable];"###⟩,
    ⟨[], r###"_46 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _47) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨[r###"_49 = discriminant(_46);"###], r###"switchInt(move _49) -> [0: bb36, 1: bb35, otherwise: bb16];"###⟩,
    ⟨[r###"_50 = move ((_46 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _50) -> [return: bb51, unwind unreachable];"###⟩,
    ⟨[r###"_52 = &((*_1).3: std::option::Option<parser::FrontendError>);"###], r###"_51 = std::option::Option::<FrontendError>::is_none(copy _52) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _51) -> [0: bb39, otherwise: bb38];"###⟩,
    ⟨[r###"_61 = &mut _3;"###], r###"_60 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::skip_field(copy _61, const "error") -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[r###"_55 = &mut _3;"###, r###"_56 = &((*_1).3: std::option::Option<parser::FrontendError>);"###], r###"_54 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::option::Option<FrontendError>>(copy _55, const "error", copy _56) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[], r###"_53 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _54) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[r###"_57 = discriminant(_53);"###], r###"switchInt(move _57) -> [0: bb46, 1: bb42, otherwise: bb16];"###⟩,
    ⟨[r###"_58 = move ((_53 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _58) -> [return: bb51, unwind unreachable];"###⟩,
    ⟨[], r###"_59 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _60) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨[r###"_62 = discriminant(_59);"###], r###"switchInt(move _62) -> [0: bb46, 1: bb45, otherwise: bb16];"###⟩,
    ⟨[r###"_63 = move ((_59 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _63) -> [return: bb51, unwind unreachable];"###⟩,
    ⟨[r###"_66 = &mut _3;"###, r###"_67 = &((*_1).4: std::vec::Vec<std::string::String>);"###], r###"_65 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<Vec<std::string::String>>(copy _66, const "assumptions", copy _67) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨[], r###"_64 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _65) -> [return: bb48, unwind unreachable];"###⟩,
    ⟨[r###"_68 = discriminant(_64);"###], r###"switchInt(move _68) -> [0: bb49, 1: bb50, otherwise: bb16];"###⟩,
    ⟨[r###"_70 = move _3;"###], r###"_0 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::end(move _70) -> [return: bb52, unwind unreachable];"###⟩,
    ⟨[r###"_69 = move ((_64 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _69) -> [return: bb51, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb52, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin65335 : Body :=
  ⟨65335, 65487, 65706, r###"fn report::_::<impl at src/report.rs:62:33: 62:42>::serialize(_1: &Timings, _2: __S) -> Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> {"###, 1, [
    ⟨[r###"_13 = const false as usize (IntToInt);"###, r###"_14 = AddWithOverflow(copy _13, const 1_usize);"###], r###"assert(!move (_14.1: bool), "attempt to compute `{} + {}`, which would overflow", move _13, const 1_usize) -> [success: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_12 = move (_14.0: usize);"###, r###"_15 = AddWithOverflow(copy _12, const 1_usize);"###], r###"assert(!move (_15.1: bool), "attempt to compute `{} + {}`, which would overflow", move _12, const 1_usize) -> [success: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_11 = move (_15.0: usize);"###, r###"_16 = AddWithOverflow(copy _11, const 1_usize);"###], r###"assert(!move (_16.1: bool), "attempt to compute `{} + {}`, which would overflow", move _11, const 1_usize) -> [success: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_10 = move (_16.0: usize);"###, r###"_17 = AddWithOverflow(copy _10, const 1_usize);"###], r###"assert(!move (_17.1: bool), "attempt to compute `{} + {}`, which would overflow", move _10, const 1_usize) -> [success: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move (_17.0: usize);"###, r###"_18 = AddWithOverflow(copy _9, const 1_usize);"###], r###"assert(!move (_18.1: bool), "attempt to compute `{} + {}`, which would overflow", move _9, const 1_usize) -> [success: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_8 = move (_18.0: usize);"###, r###"_19 = AddWithOverflow(copy _8, const 1_usize);"###], r###"assert(!move (_19.1: bool), "attempt to compute `{} + {}`, which would overflow", move _8, const 1_usize) -> [success: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_7 = move (_19.0: usize);"###, r###"_20 = AddWithOverflow(copy _7, const 1_usize);"###], r###"assert(!move (_20.1: bool), "attempt to compute `{} + {}`, which would overflow", move _7, const 1_usize) -> [success: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move (_20.0: usize);"###], r###"_5 = <__S as analysis::_::_serde::Serializer>::serialize_struct(copy _2, const "Timings", move _6) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = <Result<<__S as analysis::_::_serde::Serializer>::SerializeStruct, <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _5) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_21 = discriminant(_4);"###], r###"switchInt(move _21) -> [0: bb11, 1: bb12, otherwise: bb10];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_23 = move ((_4 as Continue).0: <__S as analysis::_::_serde::Serializer>::SerializeStruct);"###, r###"_3 = move _23;"###, r###"_26 = &mut _3;"###, r###"_27 = &((*_1).0: u128);"###], r###"_25 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<u128>(copy _26, const "parsing_ms", copy _27) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_22 = move ((_4 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _22) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨[], r###"_24 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _25) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_28 = discriminant(_24);"###], r###"switchInt(move _28) -> [0: bb15, 1: bb16, otherwise: bb10];"###⟩,
    ⟨[r###"_32 = &mut _3;"###, r###"_33 = &((*_1).1: u128);"###], r###"_31 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<u128>(copy _32, const "automata_build_ms", copy _33) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_29 = move ((_24 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _29) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[], r###"_30 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _31) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_34 = discriminant(_30);"###], r###"switchInt(move _34) -> [0: bb19, 1: bb20, otherwise: bb10];"###⟩,
    ⟨[r###"_38 = &mut _3;"###, r###"_39 = &((*_1).2: u128);"###], r###"_37 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<u128>(copy _38, const "backend_ms", copy _39) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[r###"_35 = move ((_30 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _35) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[], r###"_36 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _37) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[r###"_40 = discriminant(_36);"###], r###"switchInt(move _40) -> [0: bb23, 1: bb24, otherwise: bb10];"###⟩,
    ⟨[r###"_44 = &mut _3;"###, r###"_45 = &((*_1).3: u128);"###], r###"_43 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<u128>(copy _44, const "witness_extraction_ms", copy _45) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_41 = move ((_36 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _41) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[], r###"_42 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _43) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[r###"_46 = discriminant(_42);"###], r###"switchInt(move _46) -> [0: bb27, 1: bb28, otherwise: bb10];"###⟩,
    ⟨[r###"_50 = &mut _3;"###, r###"_51 = &((*_1).4: u128);"###], r###"_49 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<u128>(copy _50, const "witness_validation_ms", copy _51) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[r###"_47 = move ((_42 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _47) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[], r###"_48 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _49) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[r###"_52 = discriminant(_48);"###], r###"switchInt(move _52) -> [0: bb31, 1: bb32, otherwise: bb10];"###⟩,
    ⟨[r###"_56 = &mut _3;"###, r###"_57 = &((*_1).5: u128);"###], r###"_55 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<u128>(copy _56, const "rendering_ms", copy _57) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[r###"_53 = move ((_48 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _53) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[], r###"_54 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _55) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨[r###"_58 = discriminant(_54);"###], r###"switchInt(move _58) -> [0: bb35, 1: bb36, otherwise: bb10];"###⟩,
    ⟨[r###"_62 = &mut _3;"###, r###"_63 = &((*_1).6: u128);"###], r###"_61 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<u128>(copy _62, const "total_ms", copy _63) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[r###"_59 = move ((_54 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _59) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[], r###"_60 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _61) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨[r###"_64 = discriminant(_60);"###], r###"switchInt(move _64) -> [0: bb39, 1: bb40, otherwise: bb10];"###⟩,
    ⟨[r###"_66 = move _3;"###], r###"_0 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::end(move _66) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨[r###"_65 = move ((_60 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _65) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin66000 : Body :=
  ⟨66000, 66190, 66482, r###"fn report::_::<impl at src/report.rs:84:24: 84:33>::serialize(_1: &Statistics, _2: __S) -> Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> {"###, 1, [
    ⟨[r###"_14 = const false as usize (IntToInt);"###, r###"_15 = AddWithOverflow(copy _14, const 1_usize);"###], r###"assert(!move (_15.1: bool), "attempt to compute `{} + {}`, which would overflow", move _14, const 1_usize) -> [success: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_13 = move (_15.0: usize);"###, r###"_18 = &((*_1).1: std::option::Option<usize>);"###], r###"_17 = std::option::Option::<usize>::is_none(copy _18) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _17) -> [0: bb4, otherwise: bb3];"###⟩,
    ⟨[r###"_16 = const 0_usize;"###], r###"goto -> bb5;"###⟩,
    ⟨[r###"_16 = const 1_usize;"###], r###"goto -> bb5;"###⟩,
    ⟨[r###"_19 = AddWithOverflow(copy _13, copy _16);"###], r###"assert(!move (_19.1: bool), "attempt to compute `{} + {}`, which would overflow", move _13, move _16) -> [success: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_12 = move (_19.0: usize);"###, r###"_20 = AddWithOverflow(copy _12, const 1_usize);"###], r###"assert(!move (_20.1: bool), "attempt to compute `{} + {}`, which would overflow", move _12, const 1_usize) -> [success: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_11 = move (_20.0: usize);"###, r###"_21 = AddWithOverflow(copy _11, const 1_usize);"###], r###"assert(!move (_21.1: bool), "attempt to compute `{} + {}`, which would overflow", move _11, const 1_usize) -> [success: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_10 = move (_21.0: usize);"###, r###"_22 = AddWithOverflow(copy _10, const 1_usize);"###], r###"assert(!move (_22.1: bool), "attempt to compute `{} + {}`, which would overflow", move _10, const 1_usize) -> [success: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move (_22.0: usize);"###, r###"_23 = AddWithOverflow(copy _9, const 1_usize);"###], r###"assert(!move (_23.1: bool), "attempt to compute `{} + {}`, which would overflow", move _9, const 1_usize) -> [success: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_8 = move (_23.0: usize);"###, r###"_24 = AddWithOverflow(copy _8, const 1_usize);"###], r###"assert(!move (_24.1: bool), "attempt to compute `{} + {}`, which would overflow", move _8, const 1_usize) -> [success: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_7 = move (_24.0: usize);"###, r###"_25 = AddWithOverflow(copy _7, const 1_usize);"###], r###"assert(!move (_25.1: bool), "attempt to compute `{} + {}`, which would overflow", move _7, const 1_usize) -> [success: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move (_25.0: usize);"###], r###"_5 = <__S as analysis::_::_serde::Serializer>::serialize_struct(copy _2, const "Statistics", move _6) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = <Result<<__S as analysis::_::_serde::Serializer>::SerializeStruct, <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _5) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_26 = discriminant(_4);"###], r###"switchInt(move _26) -> [0: bb16, 1: bb17, otherwise: bb15];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_28 = move ((_4 as Continue).0: <__S as analysis::_::_serde::Serializer>::SerializeStruct);"###, r###"_3 = move _28;"###, r###"_31 = &mut _3;"###, r###"_32 = &((*_1).0: usize);"###], r###"_30 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<usize>(copy _31, const "left_nfa_states", copy _32) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_27 = move ((_4 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _27) -> [return: bb57, unwind unreachable];"###⟩,
    ⟨[], r###"_29 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _30) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_33 = discriminant(_29);"###], r###"switchInt(move _33) -> [0: bb20, 1: bb21, otherwise: bb15];"###⟩,
    ⟨[r###"_36 = &((*_1).1: std::option::Option<usize>);"###], r###"_35 = std::option::Option::<usize>::is_none(copy _36) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[r###"_34 = move ((_29 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _34) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _35) -> [0: bb24, otherwise: bb23];"###⟩,
    ⟨[r###"_45 = &mut _3;"###], r###"_44 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::skip_field(copy _45, const "right_nfa_states") -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_39 = &mut _3;"###, r###"_40 = &((*_1).1: std::option::Option<usize>);"###], r###"_38 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::option::Option<usize>>(copy _39, const "right_nfa_states", copy _40) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"_37 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _38) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[r###"_41 = discriminant(_37);"###], r###"switchInt(move _41) -> [0: bb31, 1: bb27, otherwise: bb15];"###⟩,
    ⟨[r###"_42 = move ((_37 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _42) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨[], r###"_43 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _44) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[r###"_46 = discriminant(_43);"###], r###"switchInt(move _46) -> [0: bb31, 1: bb30, otherwise: bb15];"###⟩,
    ⟨[r###"_47 = move ((_43 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _47) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨[r###"_50 = &mut _3;"###, r###"_51 = &((*_1).2: usize);"###], r###"_49 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<usize>(copy _50, const "visited_product_states", copy _51) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[], r###"_48 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _49) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[r###"_52 = discriminant(_48);"###], r###"switchInt(move _52) -> [0: bb34, 1: bb35, otherwise: bb15];"###⟩,
    ⟨[r###"_56 = &mut _3;"###, r###"_57 = &((*_1).3: usize);"###], r###"_55 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<usize>(copy _56, const "generated_transitions", copy _57) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[r###"_53 = move ((_48 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _53) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨[], r###"_54 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _55) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[r###"_58 = discriminant(_54);"###], r###"switchInt(move _58) -> [0: bb38, 1: bb39, otherwise: bb15];"###⟩,
    ⟨[r###"_62 = &mut _3;"###, r###"_63 = &((*_1).4: usize);"###], r###"_61 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<usize>(copy _62, const "max_product_states", copy _63) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[r###"_59 = move ((_54 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _59) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨[], r###"_60 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _61) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[r###"_64 = discriminant(_60);"###], r###"switchInt(move _64) -> [0: bb42, 1: bb43, otherwise: bb15];"###⟩,
    ⟨[r###"_68 = &mut _3;"###, r###"_69 = &((*_1).5: u64);"###], r###"_67 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<u64>(copy _68, const "timeout_ms", copy _69) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨[r###"_65 = move ((_60 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _65) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨[], r###"_66 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _67) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[r###"_70 = discriminant(_66);"###], r###"switchInt(move _70) -> [0: bb46, 1: bb47, otherwise: bb15];"###⟩,
    ⟨[r###"_74 = &mut _3;"###, r###"_75 = &((*_1).6: config::Alphabet);"###], r###"_73 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<Alphabet>(copy _74, const "alphabet", copy _75) -> [return: bb48, unwind unreachable];"###⟩,
    ⟨[r###"_71 = move ((_66 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _71) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨[], r###"_72 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _73) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨[r###"_76 = discriminant(_72);"###], r###"switchInt(move _76) -> [0: bb50, 1: bb51, otherwise: bb15];"###⟩,
    ⟨[r###"_80 = &mut _3;"###, r###"_81 = &((*_1).7: report::Timings);"###], r###"_79 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<Timings>(copy _80, const "timings", copy _81) -> [return: bb52, unwind unreachable];"###⟩,
    ⟨[r###"_77 = move ((_72 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _77) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨[], r###"_78 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _79) -> [return: bb53, unwind unreachable];"###⟩,
    ⟨[r###"_82 = discriminant(_78);"###], r###"switchInt(move _82) -> [0: bb54, 1: bb55, otherwise: bb15];"###⟩,
    ⟨[r###"_84 = move _3;"###], r###"_0 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::end(move _84) -> [return: bb57, unwind unreachable];"###⟩,
    ⟨[r###"_83 = move ((_78 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _83) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb57, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin66629 : Body :=
  ⟨66629, 66745, 66912, r###"fn report::_::<impl at src/report.rs:97:24: 97:33>::serialize(_1: &Semantics, _2: __S) -> Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> {"###, 1, [
    ⟨[r###"_11 = const false as usize (IntToInt);"###, r###"_12 = AddWithOverflow(copy _11, const 1_usize);"###], r###"assert(!move (_12.1: bool), "attempt to compute `{} + {}`, which would overflow", move _11, const 1_usize) -> [success: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_10 = move (_12.0: usize);"###, r###"_13 = AddWithOverflow(copy _10, const 1_usize);"###], r###"assert(!move (_13.1: bool), "attempt to compute `{} + {}`, which would overflow", move _10, const 1_usize) -> [success: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move (_13.0: usize);"###, r###"_14 = AddWithOverflow(copy _9, const 1_usize);"###], r###"assert(!move (_14.1: bool), "attempt to compute `{} + {}`, which would overflow", move _9, const 1_usize) -> [success: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_8 = move (_14.0: usize);"###, r###"_15 = AddWithOverflow(copy _8, const 1_usize);"###], r###"assert(!move (_15.1: bool), "attempt to compute `{} + {}`, which would overflow", move _8, const 1_usize) -> [success: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_7 = move (_15.0: usize);"###, r###"_16 = AddWithOverflow(copy _7, const 1_usize);"###], r###"assert(!move (_16.1: bool), "attempt to compute `{} + {}`, which would overflow", move _7, const 1_usize) -> [success: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move (_16.0: usize);"###], r###"_5 = <__S as analysis::_::_serde::Serializer>::serialize_struct(copy _2, const "Semantics", move _6) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = <Result<<__S as analysis::_::_serde::Serializer>::SerializeStruct, <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _5) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_17 = discriminant(_4);"###], r###"switchInt(move _17) -> [0: bb9, 1: bb10, otherwise: bb8];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_19 = move ((_4 as Continue).0: <__S as analysis::_::_serde::Serializer>::SerializeStruct);"###, r###"_3 = move _19;"###, r###"_22 = &mut _3;"###, r###"_23 = &((*_1).0: &str);"###], r###"_21 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<&str>(copy _22, const "match_mode", copy _23) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_18 = move ((_4 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _18) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[], r###"_20 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _21) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_24 = discriminant(_20);"###], r###"switchInt(move _24) -> [0: bb13, 1: bb14, otherwise: bb8];"###⟩,
    ⟨[r###"_28 = &mut _3;"###, r###"_29 = &((*_1).1: &str);"###], r###"_27 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<&str>(copy _28, const "witness_order", copy _29) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_25 = move ((_20 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _25) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"_26 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _27) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_30 = discriminant(_26);"###], r###"switchInt(move _30) -> [0: bb17, 1: bb18, otherwise: bb8];"###⟩,
    ⟨[r###"_34 = &mut _3;"###, r###"_35 = &((*_1).2: &str);"###], r###"_33 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<&str>(copy _34, const "shorthand_classes", copy _35) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_31 = move ((_26 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _31) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"_32 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _33) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_36 = discriminant(_32);"###], r###"switchInt(move _36) -> [0: bb21, 1: bb22, otherwise: bb8];"###⟩,
    ⟨[r###"_40 = &mut _3;"###, r###"_41 = &((*_1).3: bool);"###], r###"_39 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<bool>(copy _40, const "dot_matches_newline", copy _41) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_37 = move ((_32 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _37) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"_38 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _39) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_42 = discriminant(_38);"###], r###"switchInt(move _42) -> [0: bb25, 1: bb26, otherwise: bb8];"###⟩,
    ⟨[r###"_46 = &mut _3;"###, r###"_47 = &((*_1).4: bool);"###], r###"_45 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<bool>(copy _46, const "bounded", copy _47) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[r###"_43 = move ((_38 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _43) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"_44 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _45) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_48 = discriminant(_44);"###], r###"switchInt(move _48) -> [0: bb29, 1: bb30, otherwise: bb8];"###⟩,
    ⟨[r###"_50 = move _3;"###], r###"_0 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::end(move _50) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[r###"_49 = move ((_44 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _49) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin67183 : Body :=
  ⟨67183, 67407, 67730, r###"fn report::_::<impl at src/report.rs:106:24: 106:33>::serialize(_1: &OrientationProbeStatistics, _2: __S) -> Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> {"###, 1, [
    ⟨[r###"_17 = const false as usize (IntToInt);"###, r###"_18 = AddWithOverflow(copy _17, const 1_usize);"###], r###"assert(!move (_18.1: bool), "attempt to compute `{} + {}`, which would overflow", move _17, const 1_usize) -> [success: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_16 = move (_18.0: usize);"###, r###"_19 = AddWithOverflow(copy _16, const 1_usize);"###], r###"assert(!move (_19.1: bool), "attempt to compute `{} + {}`, which would overflow", move _16, const 1_usize) -> [success: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_15 = move (_19.0: usize);"###, r###"_20 = AddWithOverflow(copy _15, const 1_usize);"###], r###"assert(!move (_20.1: bool), "attempt to compute `{} + {}`, which would overflow", move _15, const 1_usize) -> [success: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_14 = move (_20.0: usize);"###, r###"_21 = AddWithOverflow(copy _14, const 1_usize);"###], r###"assert(!move (_21.1: bool), "attempt to compute `{} + {}`, which would overflow", move _14, const 1_usize) -> [success: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_13 = move (_21.0: usize);"###, r###"_22 = AddWithOverflow(copy _13, const 1_usize);"###], r###"assert(!move (_22.1: bool), "attempt to compute `{} + {}`, which would overflow", move _13, const 1_usize) -> [success: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_12 = move (_22.0: usize);"###, r###"_23 = AddWithOverflow(copy _12, const 1_usize);"###], r###"assert(!move (_23.1: bool), "attempt to compute `{} + {}`, which would overflow", move _12, const 1_usize) -> [success: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_11 = move (_23.0: usize);"###, r###"_24 = AddWithOverflow(copy _11, const 1_usize);"###], r###"assert(!move (_24.1: bool), "attempt to compute `{} + {}`, which would overflow", move _11, const 1_usize) -> [success: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_10 = move (_24.0: usize);"###, r###"_25 = AddWithOverflow(copy _10, const 1_usize);"###], r###"assert(!move (_25.1: bool), "attempt to compute `{} + {}`, which would overflow", move _10, const 1_usize) -> [success: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move (_25.0: usize);"###, r###"_26 = AddWithOverflow(copy _9, const 1_usize);"###], r###"assert(!move (_26.1: bool), "attempt to compute `{} + {}`, which would overflow", move _9, const 1_usize) -> [success: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_8 = move (_26.0: usize);"###, r###"_27 = AddWithOverflow(copy _8, const 1_usize);"###], r###"assert(!move (_27.1: bool), "attempt to compute `{} + {}`, which would overflow", move _8, const 1_usize) -> [success: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_7 = move (_27.0: usize);"###, r###"_28 = AddWithOverflow(copy _7, const 1_usize);"###], r###"assert(!move (_28.1: bool), "attempt to compute `{} + {}`, which would overflow", move _7, const 1_usize) -> [success: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move (_28.0: usize);"###], r###"_5 = <__S as analysis::_::_serde::Serializer>::serialize_struct(copy _2, const "OrientationProbeStatistics", move _6) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = <Result<<__S as analysis::_::_serde::Serializer>::SerializeStruct, <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _5) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_29 = discriminant(_4);"###], r###"switchInt(move _29) -> [0: bb15, 1: bb16, otherwise: bb14];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_31 = move ((_4 as Continue).0: <__S as analysis::_::_serde::Serializer>::SerializeStruct);"###, r###"_3 = move _31;"###, r###"_34 = &mut _3;"###, r###"_35 = &((*_1).0: std::string::String);"###], r###"_33 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::string::String>(copy _34, const "status", copy _35) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_30 = move ((_4 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _30) -> [return: bb62, unwind unreachable];"###⟩,
    ⟨[], r###"_32 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _33) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_36 = discriminant(_32);"###], r###"switchInt(move _36) -> [0: bb19, 1: bb20, otherwise: bb14];"###⟩,
    ⟨[r###"_40 = &mut _3;"###, r###"_41 = &((*_1).1: usize);"###], r###"_39 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<usize>(copy _40, const "visited_states", copy _41) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[r###"_37 = move ((_32 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _37) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_38 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _39) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[r###"_42 = discriminant(_38);"###], r###"switchInt(move _42) -> [0: bb23, 1: bb24, otherwise: bb14];"###⟩,
    ⟨[r###"_46 = &mut _3;"###, r###"_47 = &((*_1).2: usize);"###], r###"_45 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<usize>(copy _46, const "generated_transitions", copy _47) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_43 = move ((_38 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _43) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_44 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _45) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[r###"_48 = discriminant(_44);"###], r###"switchInt(move _48) -> [0: bb27, 1: bb28, otherwise: bb14];"###⟩,
    ⟨[r###"_52 = &mut _3;"###, r###"_53 = &((*_1).3: usize);"###], r###"_51 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<usize>(copy _52, const "state_budget", copy _53) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[r###"_49 = move ((_44 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _49) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_50 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _51) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[r###"_54 = discriminant(_50);"###], r###"switchInt(move _54) -> [0: bb31, 1: bb32, otherwise: bb14];"###⟩,
    ⟨[r###"_58 = &mut _3;"###, r###"_59 = &((*_1).4: u64);"###], r###"_57 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<u64>(copy _58, const "timeout_ms", copy _59) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[r###"_55 = move ((_50 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _55) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_56 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _57) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨[r###"_60 = discriminant(_56);"###], r###"switchInt(move _60) -> [0: bb35, 1: bb36, otherwise: bb14];"###⟩,
    ⟨[r###"_64 = &mut _3;"###, r###"_65 = &((*_1).5: u32);"###], r###"_63 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<u32>(copy _64, const "state_pressure_milli", copy _65) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[r###"_61 = move ((_56 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _61) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_62 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _63) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨[r###"_66 = discriminant(_62);"###], r###"switchInt(move _66) -> [0: bb39, 1: bb40, otherwise: bb14];"###⟩,
    ⟨[r###"_70 = &mut _3;"###, r###"_71 = &((*_1).6: u32);"###], r###"_69 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<u32>(copy _70, const "time_pressure_milli", copy _71) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[r###"_67 = move ((_62 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _67) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_68 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _69) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨[r###"_72 = discriminant(_68);"###], r###"switchInt(move _72) -> [0: bb43, 1: bb44, otherwise: bb14];"###⟩,
    ⟨[r###"_76 = &mut _3;"###, r###"_77 = &((*_1).7: u64);"###], r###"_75 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<u64>(copy _76, const "transition_fanout_milli", copy _77) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[r###"_73 = move ((_68 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _73) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_74 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _75) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[r###"_78 = discriminant(_74);"###], r###"switchInt(move _78) -> [0: bb47, 1: bb48, otherwise: bb14];"###⟩,
    ⟨[r###"_82 = &mut _3;"###, r###"_83 = &((*_1).8: usize);"###], r###"_81 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<usize>(copy _82, const "start_subset_product", copy _83) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨[r###"_79 = move ((_74 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _79) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_80 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _81) -> [return: bb50, unwind unreachable];"###⟩,
    ⟨[r###"_84 = discriminant(_80);"###], r###"switchInt(move _84) -> [0: bb51, 1: bb52, otherwise: bb14];"###⟩,
    ⟨[r###"_88 = &mut _3;"###, r###"_89 = &((*_1).9: usize);"###], r###"_87 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<usize>(copy _88, const "start_symbolic_branches", copy _89) -> [return: bb53, unwind unreachable];"###⟩,
    ⟨[r###"_85 = move ((_80 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _85) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_86 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _87) -> [return: bb54, unwind unreachable];"###⟩,
    ⟨[r###"_90 = discriminant(_86);"###], r###"switchInt(move _90) -> [0: bb55, 1: bb56, otherwise: bb14];"###⟩,
    ⟨[r###"_94 = &mut _3;"###, r###"_95 = &((*_1).10: u64);"###], r###"_93 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<u64>(copy _94, const "projected_cost", copy _95) -> [return: bb57, unwind unreachable];"###⟩,
    ⟨[r###"_91 = move ((_86 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _91) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_92 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _93) -> [return: bb58, unwind unreachable];"###⟩,
    ⟨[r###"_96 = discriminant(_92);"###], r###"switchInt(move _96) -> [0: bb59, 1: bb60, otherwise: bb14];"###⟩,
    ⟨[r###"_98 = move _3;"###], r###"_0 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::end(move _98) -> [return: bb62, unwind unreachable];"###⟩,
    ⟨[r###"_97 = move ((_92 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _97) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb62, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin67954 : Body :=
  ⟨67954, 68108, 68348, r###"fn report::_::<impl at src/report.rs:121:24: 121:33>::serialize(_1: &OrientationSelection, _2: __S) -> Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> {"###, 1, [
    ⟨[r###"_12 = const false as usize (IntToInt);"###, r###"_13 = AddWithOverflow(copy _12, const 1_usize);"###], r###"assert(!move (_13.1: bool), "attempt to compute `{} + {}`, which would overflow", move _12, const 1_usize) -> [success: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_11 = move (_13.0: usize);"###, r###"_14 = AddWithOverflow(copy _11, const 1_usize);"###], r###"assert(!move (_14.1: bool), "attempt to compute `{} + {}`, which would overflow", move _11, const 1_usize) -> [success: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_10 = move (_14.0: usize);"###, r###"_15 = AddWithOverflow(copy _10, const 1_usize);"###], r###"assert(!move (_15.1: bool), "attempt to compute `{} + {}`, which would overflow", move _10, const 1_usize) -> [success: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move (_15.0: usize);"###, r###"_16 = AddWithOverflow(copy _9, const 1_usize);"###], r###"assert(!move (_16.1: bool), "attempt to compute `{} + {}`, which would overflow", move _9, const 1_usize) -> [success: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_8 = move (_16.0: usize);"###, r###"_17 = AddWithOverflow(copy _8, const 1_usize);"###], r###"assert(!move (_17.1: bool), "attempt to compute `{} + {}`, which would overflow", move _8, const 1_usize) -> [success: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_7 = move (_17.0: usize);"###, r###"_20 = &((*_1).5: std::option::Option<report::OrientationProbeStatistics>);"###], r###"_19 = std::option::Option::<OrientationProbeStatistics>::is_none(copy _20) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _19) -> [0: bb8, otherwise: bb7];"###⟩,
    ⟨[r###"_18 = const 0_usize;"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_18 = const 1_usize;"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_21 = AddWithOverflow(copy _7, copy _18);"###], r###"assert(!move (_21.1: bool), "attempt to compute `{} + {}`, which would overflow", move _7, move _18) -> [success: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move (_21.0: usize);"###], r###"_5 = <__S as analysis::_::_serde::Serializer>::serialize_struct(copy _2, const "OrientationSelection", move _6) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = <Result<<__S as analysis::_::_serde::Serializer>::SerializeStruct, <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _5) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_22 = discriminant(_4);"###], r###"switchInt(move _22) -> [0: bb14, 1: bb15, otherwise: bb13];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_24 = move ((_4 as Continue).0: <__S as analysis::_::_serde::Serializer>::SerializeStruct);"###, r###"_3 = move _24;"###, r###"_27 = &mut _3;"###, r###"_28 = &((*_1).0: &str);"###], r###"_26 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<&str>(copy _27, const "selector", copy _28) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_23 = move ((_4 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _23) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨[], r###"_25 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _26) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_29 = discriminant(_25);"###], r###"switchInt(move _29) -> [0: bb18, 1: bb19, otherwise: bb13];"###⟩,
    ⟨[r###"_33 = &mut _3;"###, r###"_34 = &((*_1).1: std::string::String);"###], r###"_32 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::string::String>(copy _33, const "selected", copy _34) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_30 = move ((_25 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _30) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"_31 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _32) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[r###"_35 = discriminant(_31);"###], r###"switchInt(move _35) -> [0: bb22, 1: bb23, otherwise: bb13];"###⟩,
    ⟨[r###"_39 = &mut _3;"###, r###"_40 = &((*_1).2: std::string::String);"###], r###"_38 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::string::String>(copy _39, const "reason", copy _40) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_36 = move ((_31 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _36) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"_37 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _38) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_41 = discriminant(_37);"###], r###"switchInt(move _41) -> [0: bb26, 1: bb27, otherwise: bb13];"###⟩,
    ⟨[r###"_45 = &mut _3;"###, r###"_46 = &((*_1).3: u8);"###], r###"_44 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<u8>(copy _45, const "hysteresis_percent", copy _46) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_42 = move ((_37 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _42) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"_43 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _44) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[r###"_47 = discriminant(_43);"###], r###"switchInt(move _47) -> [0: bb30, 1: bb31, otherwise: bb13];"###⟩,
    ⟨[r###"_51 = &mut _3;"###, r###"_52 = &((*_1).4: report::OrientationProbeStatistics);"###], r###"_50 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<OrientationProbeStatistics>(copy _51, const "forward", copy _52) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[r###"_48 = move ((_43 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _48) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"_49 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _50) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[r###"_53 = discriminant(_49);"###], r###"switchInt(move _53) -> [0: bb34, 1: bb35, otherwise: bb13];"###⟩,
    ⟨[r###"_56 = &((*_1).5: std::option::Option<report::OrientationProbeStatistics>);"###], r###"_55 = std::option::Option::<OrientationProbeStatistics>::is_none(copy _56) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[r###"_54 = move ((_49 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _54) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _55) -> [0: bb38, otherwise: bb37];"###⟩,
    ⟨[r###"_65 = &mut _3;"###], r###"_64 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::skip_field(copy _65, const "reversed") -> [return: bb42, unwind unreachable];"###⟩,
    ⟨[r###"_59 = &mut _3;"###, r###"_60 = &((*_1).5: std::option::Option<report::OrientationProbeStatistics>);"###], r###"_58 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::option::Option<OrientationProbeStatistics>>(copy _59, const "reversed", copy _60) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨[], r###"_57 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _58) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[r###"_61 = discriminant(_57);"###], r###"switchInt(move _61) -> [0: bb45, 1: bb41, otherwise: bb13];"###⟩,
    ⟨[r###"_62 = move ((_57 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _62) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"_63 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _64) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[r###"_66 = discriminant(_63);"###], r###"switchInt(move _66) -> [0: bb45, 1: bb44, otherwise: bb13];"###⟩,
    ⟨[r###"_67 = move ((_63 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _67) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[r###"_68 = move _3;"###], r###"_0 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::end(move _68) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin68483 : Body :=
  ⟨68483, 68601, 68789, r###"fn report::_::<impl at src/report.rs:132:24: 132:33>::serialize(_1: &BackendInfo, _2: __S) -> Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> {"###, 1, [
    ⟨[r###"_10 = const false as usize (IntToInt);"###, r###"_11 = AddWithOverflow(copy _10, const 1_usize);"###], r###"assert(!move (_11.1: bool), "attempt to compute `{} + {}`, which would overflow", move _10, const 1_usize) -> [success: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move (_11.0: usize);"###, r###"_12 = AddWithOverflow(copy _9, const 1_usize);"###], r###"assert(!move (_12.1: bool), "attempt to compute `{} + {}`, which would overflow", move _9, const 1_usize) -> [success: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_8 = move (_12.0: usize);"###, r###"_13 = AddWithOverflow(copy _8, const 1_usize);"###], r###"assert(!move (_13.1: bool), "attempt to compute `{} + {}`, which would overflow", move _8, const 1_usize) -> [success: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_7 = move (_13.0: usize);"###, r###"_16 = &((*_1).3: std::option::Option<report::OrientationSelection>);"###], r###"_15 = std::option::Option::<OrientationSelection>::is_none(copy _16) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _15) -> [0: bb6, otherwise: bb5];"###⟩,
    ⟨[r###"_14 = const 0_usize;"###], r###"goto -> bb7;"###⟩,
    ⟨[r###"_14 = const 1_usize;"###], r###"goto -> bb7;"###⟩,
    ⟨[r###"_17 = AddWithOverflow(copy _7, copy _14);"###], r###"assert(!move (_17.1: bool), "attempt to compute `{} + {}`, which would overflow", move _7, move _14) -> [success: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move (_17.0: usize);"###], r###"_5 = <__S as analysis::_::_serde::Serializer>::serialize_struct(copy _2, const "BackendInfo", move _6) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = <Result<<__S as analysis::_::_serde::Serializer>::SerializeStruct, <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _5) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_18 = discriminant(_4);"###], r###"switchInt(move _18) -> [0: bb12, 1: bb13, otherwise: bb11];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_20 = move ((_4 as Continue).0: <__S as analysis::_::_serde::Serializer>::SerializeStruct);"###, r###"_3 = move _20;"###, r###"_23 = &mut _3;"###, r###"_24 = &((*_1).0: std::string::String);"###], r###"_22 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::string::String>(copy _23, const "name", copy _24) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_19 = move ((_4 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _19) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[], r###"_21 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _22) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_25 = discriminant(_21);"###], r###"switchInt(move _25) -> [0: bb16, 1: bb17, otherwise: bb11];"###⟩,
    ⟨[r###"_29 = &mut _3;"###, r###"_30 = &((*_1).1: std::string::String);"###], r###"_28 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::string::String>(copy _29, const "version", copy _30) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_26 = move ((_21 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _26) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[], r###"_27 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _28) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_31 = discriminant(_27);"###], r###"switchInt(move _31) -> [0: bb20, 1: bb21, otherwise: bb11];"###⟩,
    ⟨[r###"_35 = &mut _3;"###, r###"_36 = &((*_1).2: std::string::String);"###], r###"_34 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::string::String>(copy _35, const "orientation", copy _36) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[r###"_32 = move ((_27 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _32) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[], r###"_33 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _34) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_37 = discriminant(_33);"###], r###"switchInt(move _37) -> [0: bb24, 1: bb25, otherwise: bb11];"###⟩,
    ⟨[r###"_40 = &((*_1).3: std::option::Option<report::OrientationSelection>);"###], r###"_39 = std::option::Option::<OrientationSelection>::is_none(copy _40) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[r###"_38 = move ((_33 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _38) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _39) -> [0: bb28, otherwise: bb27];"###⟩,
    ⟨[r###"_49 = &mut _3;"###], r###"_48 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::skip_field(copy _49, const "orientation_selection") -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[r###"_43 = &mut _3;"###, r###"_44 = &((*_1).3: std::option::Option<report::OrientationSelection>);"###], r###"_42 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::option::Option<OrientationSelection>>(copy _43, const "orientation_selection", copy _44) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[], r###"_41 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _42) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[r###"_45 = discriminant(_41);"###], r###"switchInt(move _45) -> [0: bb35, 1: bb31, otherwise: bb11];"###⟩,
    ⟨[r###"_46 = move ((_41 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _46) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[], r###"_47 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _48) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[r###"_50 = discriminant(_47);"###], r###"switchInt(move _50) -> [0: bb35, 1: bb34, otherwise: bb11];"###⟩,
    ⟨[r###"_51 = move ((_47 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _51) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[r###"_52 = move _3;"###], r###"_0 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::end(move _52) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pin69034 : Body :=
  ⟨69034, 69242, 69560, r###"fn report::_::<impl at src/report.rs:143:24: 143:33>::serialize(_1: &report::Report, _2: __S) -> Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> {"###, 1, [
    ⟨[r###"_15 = const false as usize (IntToInt);"###, r###"_16 = AddWithOverflow(copy _15, const 1_usize);"###], r###"assert(!move (_16.1: bool), "attempt to compute `{} + {}`, which would overflow", move _15, const 1_usize) -> [success: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_14 = move (_16.0: usize);"###, r###"_17 = AddWithOverflow(copy _14, const 1_usize);"###], r###"assert(!move (_17.1: bool), "attempt to compute `{} + {}`, which would overflow", move _14, const 1_usize) -> [success: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_13 = move (_17.0: usize);"###, r###"_18 = AddWithOverflow(copy _13, const 1_usize);"###], r###"assert(!move (_18.1: bool), "attempt to compute `{} + {}`, which would overflow", move _13, const 1_usize) -> [success: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_12 = move (_18.0: usize);"###, r###"_19 = AddWithOverflow(copy _12, const 1_usize);"###], r###"assert(!move (_19.1: bool), "attempt to compute `{} + {}`, which would overflow", move _12, const 1_usize) -> [success: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_11 = move (_19.0: usize);"###, r###"_20 = AddWithOverflow(copy _11, const 1_usize);"###], r###"assert(!move (_20.1: bool), "attempt to compute `{} + {}`, which would overflow", move _11, const 1_usize) -> [success: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_10 = move (_20.0: usize);"###, r###"_23 = &((*_1).5: std::option::Option<report::Witness>);"###], r###"_22 = std::option::Option::<Witness>::is_none(copy _23) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _22) -> [0: bb8, otherwise: bb7];"###⟩,
    ⟨[r###"_21 = const 0_usize;"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_21 = const 1_usize;"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_24 = AddWithOverflow(copy _10, copy _21);"###], r###"assert(!move (_24.1: bool), "attempt to compute `{} + {}`, which would overflow", move _10, move _21) -> [success: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_9 = move (_24.0: usize);"###, r###"_25 = AddWithOverflow(copy _9, const 1_usize);"###], r###"assert(!move (_25.1: bool), "attempt to compute `{} + {}`, which would overflow", move _9, const 1_usize) -> [success: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_8 = move (_25.0: usize);"###, r###"_26 = AddWithOverflow(copy _8, const 1_usize);"###], r###"assert(!move (_26.1: bool), "attempt to compute `{} + {}`, which would overflow", move _8, const 1_usize) -> [success: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_7 = move (_26.0: usize);"###, r###"_27 = AddWithOverflow(copy _7, const 1_usize);"###], r###"assert(!move (_27.1: bool), "attempt to compute `{} + {}`, which would overflow", move _7, const 1_usize) -> [success: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move (_27.0: usize);"###], r###"_5 = <__S as analysis::_::_serde::Serializer>::serialize_struct(copy _2, const "Report", move _6) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = <Result<<__S as analysis::_::_serde::Serializer>::SerializeStruct, <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _5) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_28 = discriminant(_4);"###], r###"switchInt(move _28) -> [0: bb17, 1: bb18, otherwise: bb16];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_30 = move ((_4 as Continue).0: <__S as analysis::_::_serde::Serializer>::SerializeStruct);"###, r###"_3 = move _30;"###, r###"_33 = &mut _3;"###, r###"_34 = &((*_1).0: &str);"###], r###"_32 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<&str>(copy _33, const "schema_version", copy _34) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_29 = move ((_4 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _29) -> [return: bb62, unwind unreachable];"###⟩,
    ⟨[], r###"_31 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _32) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_35 = discriminant(_31);"###], r###"switchInt(move _35) -> [0: bb21, 1: bb22, otherwise: bb16];"###⟩,
    ⟨[r###"_39 = &mut _3;"###, r###"_40 = &((*_1).1: &str);"###], r###"_38 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<&str>(copy _39, const "tool_version", copy _40) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_36 = move ((_31 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _36) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_37 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _38) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_41 = discriminant(_37);"###], r###"switchInt(move _41) -> [0: bb25, 1: bb26, otherwise: bb16];"###⟩,
    ⟨[r###"_45 = &mut _3;"###, r###"_46 = &((*_1).2: report::BackendInfo);"###], r###"_44 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<BackendInfo>(copy _45, const "backend", copy _46) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[r###"_42 = move ((_37 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _42) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_43 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _44) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_47 = discriminant(_43);"###], r###"switchInt(move _47) -> [0: bb29, 1: bb30, otherwise: bb16];"###⟩,
    ⟨[r###"_51 = &mut _3;"###, r###"_52 = &((*_1).3: analysis::Query);"###], r###"_50 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<Query>(copy _51, const "query", copy _52) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[r###"_48 = move ((_43 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _48) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_49 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _50) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[r###"_53 = discriminant(_49);"###], r###"switchInt(move _53) -> [0: bb33, 1: bb34, otherwise: bb16];"###⟩,
    ⟨[r###"_57 = &mut _3;"###, r###"_58 = &((*_1).4: report::Verdict);"###], r###"_56 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<Verdict>(copy _57, const "verdict", copy _58) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨[r###"_54 = move ((_49 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _54) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_55 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _56) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[r###"_59 = discriminant(_55);"###], r###"switchInt(move _59) -> [0: bb37, 1: bb38, otherwise: bb16];"###⟩,
    ⟨[r###"_62 = &((*_1).5: std::option::Option<report::Witness>);"###], r###"_61 = std::option::Option::<Witness>::is_none(copy _62) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨[r###"_60 = move ((_55 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _60) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _61) -> [0: bb41, otherwise: bb40];"###⟩,
    ⟨[r###"_71 = &mut _3;"###], r###"_70 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::skip_field(copy _71, const "witness") -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[r###"_65 = &mut _3;"###, r###"_66 = &((*_1).5: std::option::Option<report::Witness>);"###], r###"_64 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<std::option::Option<Witness>>(copy _65, const "witness", copy _66) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨[], r###"_63 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _64) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[r###"_67 = discriminant(_63);"###], r###"switchInt(move _67) -> [0: bb48, 1: bb44, otherwise: bb16];"###⟩,
    ⟨[r###"_68 = move ((_63 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _68) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_69 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _70) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[r###"_72 = discriminant(_69);"###], r###"switchInt(move _72) -> [0: bb48, 1: bb47, otherwise: bb16];"###⟩,
    ⟨[r###"_73 = move ((_69 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _73) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[r###"_76 = &mut _3;"###, r###"_77 = &((*_1).6: report::Diagnostic);"###], r###"_75 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<Diagnostic>(copy _76, const "diagnostic", copy _77) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨[], r###"_74 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _75) -> [return: bb50, unwind unreachable];"###⟩,
    ⟨[r###"_78 = discriminant(_74);"###], r###"switchInt(move _78) -> [0: bb51, 1: bb52, otherwise: bb16];"###⟩,
    ⟨[r###"_82 = &mut _3;"###, r###"_83 = &((*_1).7: report::Statistics);"###], r###"_81 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<Statistics>(copy _82, const "statistics", copy _83) -> [return: bb53, unwind unreachable];"###⟩,
    ⟨[r###"_79 = move ((_74 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _79) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_80 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _81) -> [return: bb54, unwind unreachable];"###⟩,
    ⟨[r###"_84 = discriminant(_80);"###], r###"switchInt(move _84) -> [0: bb55, 1: bb56, otherwise: bb16];"###⟩,
    ⟨[r###"_88 = &mut _3;"###, r###"_89 = &((*_1).8: report::Semantics);"###], r###"_87 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::serialize_field::<Semantics>(copy _88, const "semantics", copy _89) -> [return: bb57, unwind unreachable];"###⟩,
    ⟨[r###"_85 = move ((_80 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _85) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_86 = <Result<(), <__S as analysis::_::_serde::Serializer>::Error> as Try>::branch(move _87) -> [return: bb58, unwind unreachable];"###⟩,
    ⟨[r###"_90 = discriminant(_86);"###], r###"switchInt(move _90) -> [0: bb59, 1: bb60, otherwise: bb16];"###⟩,
    ⟨[r###"_92 = move _3;"###], r###"_0 = <<__S as analysis::_::_serde::Serializer>::SerializeStruct as SerializeStruct>::end(move _92) -> [return: bb62, unwind unreachable];"###⟩,
    ⟨[r###"_91 = move ((_86 as Break).0: std::result::Result<!, <__S as analysis::_::_serde::Serializer>::Error>);"###], r###"_0 = <Result<<__S as analysis::_::_serde::Serializer>::Ok, <__S as analysis::_::_serde::Serializer>::Error> as FromResidual<Result<!, <__S as analysis::_::_serde::Serializer>::Error>>>::from_residual(copy _91) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb62, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def pinBodies : List Body := [
  pin5478,
  pin52992,
  pin53264,
  pin64115,
  pin64171,
  pin64308,
  pin64676,
  pin65335,
  pin66000,
  pin66629,
  pin67183,
  pin67954,
  pin68483,
  pin69034]

def cli274 : Body :=
  ⟨274, 281, 292, r###"fn <impl at src/main.rs:21:17: 21:23>::command() -> clap::Command {"###, 1, [
    ⟨[], r###"_1 = clap::Command::new::<&str>(const "regexrel") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = <Cli as clap::Args>::augment_args(copy _1) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli322 : Body :=
  ⟨322, 328, 344, r###"fn <impl at src/main.rs:21:17: 21:23>::from_arg_matches(_1: &ArgMatches) -> Result<Cli, clap::error::Error> {"###, 1, [
    ⟨[], r###"_3 = <ArgMatches as Clone>::clone(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_2 = &mut _3;"###], r###"_0 = <Cli as FromArgMatches>::from_arg_matches_mut(copy _2) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli346 : Body :=
  ⟨346, 528, 860, r###"fn <impl at src/main.rs:21:17: 21:23>::from_arg_matches_mut(_1: &mut ArgMatches) -> Result<Cli, clap::error::Error> {"###, 1, [
    ⟨[r###"_4 = const "config";"###], r###"_3 = ArgMatches::remove_one::<PathBuf>(copy _1, move _4) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_6 = const "alphabet";"###], r###"_5 = ArgMatches::remove_one::<AlphabetArg>(copy _1, move _6) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_8 = const "max_product_states";"###], r###"_7 = ArgMatches::remove_one::<usize>(copy _1, move _8) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_10 = const "timeout_ms";"###], r###"_9 = ArgMatches::remove_one::<u64>(copy _1, move _10) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_12 = const "max_repeat";"###], r###"_11 = ArgMatches::remove_one::<usize>(copy _1, move _12) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_14 = const "dot_matches_newline";"###], r###"_13 = ArgMatches::remove_one::<bool>(copy _1, move _14) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_18 = const "json";"###], r###"_17 = ArgMatches::remove_one::<bool>(copy _1, move _18) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_16 = Option::<bool>::ok_or_else::<clap::error::Error, {closure@src/main.rs:71:11: 71:15}>(move _17, const ZeroSized: {closure@src/main.rs:71:11: 71:15}) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"_15 = <Result<bool, clap::error::Error> as Try>::branch(move _16) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_19 = discriminant(_15);"###], r###"switchInt(move _19) -> [0: bb11, 1: bb12, otherwise: bb10];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_21 = copy ((_15 as Continue).0: bool);"###, r###"_25 = const "stats";"###], r###"_24 = ArgMatches::remove_one::<bool>(copy _1, move _25) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_20 = move ((_15 as Break).0: std::result::Result<!, clap::error::Error>);"###], r###"_0 = <Result<Cli, clap::error::Error> as FromResidual<Result<!, clap::error::Error>>>::from_residual(copy _20) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb70, unwind unreachable];"###⟩,
    ⟨[], r###"_23 = Option::<bool>::ok_or_else::<clap::error::Error, {closure@src/main.rs:75:12: 75:16}>(move _24, const ZeroSized: {closure@src/main.rs:75:12: 75:16}) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"_22 = <Result<bool, clap::error::Error> as Try>::branch(move _23) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_26 = discriminant(_22);"###], r###"switchInt(move _26) -> [0: bb17, 1: bb18, otherwise: bb10];"###⟩,
    ⟨[r###"_28 = copy ((_22 as Continue).0: bool);"###, r###"_32 = const "print_config";"###], r###"_31 = ArgMatches::remove_one::<bool>(copy _1, move _32) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_27 = move ((_22 as Break).0: std::result::Result<!, clap::error::Error>);"###], r###"_0 = <Result<Cli, clap::error::Error> as FromResidual<Result<!, clap::error::Error>>>::from_residual(copy _27) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb70, unwind unreachable];"###⟩,
    ⟨[], r###"_30 = Option::<bool>::ok_or_else::<clap::error::Error, {closure@src/main.rs:79:19: 79:23}>(move _31, const ZeroSized: {closure@src/main.rs:79:19: 79:23}) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[], r###"_29 = <Result<bool, clap::error::Error> as Try>::branch(move _30) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[r###"_33 = discriminant(_29);"###], r###"switchInt(move _33) -> [0: bb23, 1: bb24, otherwise: bb10];"###⟩,
    ⟨[r###"_35 = copy ((_29 as Continue).0: bool);"###, r###"_39 = const "fail_on";"###], r###"_38 = ArgMatches::remove_one::<FailOn>(copy _1, move _39) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[r###"_34 = move ((_29 as Break).0: std::result::Result<!, clap::error::Error>);"###], r###"_0 = <Result<Cli, clap::error::Error> as FromResidual<Result<!, clap::error::Error>>>::from_residual(copy _34) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb70, unwind unreachable];"###⟩,
    ⟨[], r###"_37 = Option::<FailOn>::ok_or_else::<clap::error::Error, {closure@src/main.rs:83:14: 83:20}>(move _38, const ZeroSized: {closure@src/main.rs:83:14: 83:20}) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[], r###"_36 = <Result<FailOn, clap::error::Error> as Try>::branch(move _37) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_40 = discriminant(_36);"###], r###"switchInt(move _40) -> [0: bb29, 1: bb30, otherwise: bb10];"###⟩,
    ⟨[r###"_42 = copy ((_36 as Continue).0: FailOn);"###, r###"_44 = const "ci_exit_code";"###], r###"_43 = ArgMatches::remove_one::<i32>(copy _1, move _44) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[r###"_41 = move ((_36 as Break).0: std::result::Result<!, clap::error::Error>);"###], r###"_0 = <Result<Cli, clap::error::Error> as FromResidual<Result<!, clap::error::Error>>>::from_residual(copy _41) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb70, unwind unreachable];"###⟩,
    ⟨[r###"_48 = const "backend";"###], r###"_47 = ArgMatches::remove_one::<BackendArg>(copy _1, move _48) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[], r###"_46 = Option::<BackendArg>::ok_or_else::<clap::error::Error, {closure@src/main.rs:93:14: 93:24}>(move _47, const ZeroSized: {closure@src/main.rs:93:14: 93:24}) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨[], r###"_45 = <Result<BackendArg, clap::error::Error> as Try>::branch(move _46) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨[r###"_49 = discriminant(_45);"###], r###"switchInt(move _49) -> [0: bb36, 1: bb37, otherwise: bb10];"###⟩,
    ⟨[r###"_51 = copy ((_45 as Continue).0: BackendArg);"###, r###"_55 = const "orientation";"###], r###"_54 = ArgMatches::remove_one::<OrientationArg>(copy _1, move _55) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨[r###"_50 = move ((_45 as Break).0: std::result::Result<!, clap::error::Error>);"###], r###"_0 = <Result<Cli, clap::error::Error> as FromResidual<Result<!, clap::error::Error>>>::from_residual(copy _50) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb70, unwind unreachable];"###⟩,
    ⟨[], r###"_53 = Option::<OrientationArg>::ok_or_else::<clap::error::Error, {closure@src/main.rs:100:18: 100:32}>(move _54, const ZeroSized: {closure@src/main.rs:100:18: 100:32}) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[], r###"_52 = <Result<OrientationArg, clap::error::Error> as Try>::branch(move _53) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[r###"_56 = discriminant(_52);"###], r###"switchInt(move _56) -> [0: bb42, 1: bb43, otherwise: bb10];"###⟩,
    ⟨[r###"_58 = copy ((_52 as Continue).0: OrientationArg);"###, r###"_62 = const "abstraction_inner";"###], r###"_61 = ArgMatches::remove_one::<AbstractionInnerArg>(copy _1, move _62) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[r###"_57 = move ((_52 as Break).0: std::result::Result<!, clap::error::Error>);"###], r###"_0 = <Result<Cli, clap::error::Error> as FromResidual<Result<!, clap::error::Error>>>::from_residual(copy _57) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb70, unwind unreachable];"###⟩,
    ⟨[], r###"_60 = Option::<AbstractionInnerArg>::ok_or_else::<clap::error::Error, {closure@src/main.rs:111:24: 111:43}>(move _61, const ZeroSized: {closure@src/main.rs:111:24: 111:43}) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"_59 = <Result<AbstractionInnerArg, clap::error::Error> as Try>::branch(move _60) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨[r###"_63 = discriminant(_59);"###], r###"switchInt(move _63) -> [0: bb48, 1: bb49, otherwise: bb10];"###⟩,
    ⟨[r###"_65 = copy ((_59 as Continue).0: AbstractionInnerArg);"###, r###"_67 = const "draw";"###], r###"_66 = ArgMatches::remove_one::<DrawKindArg>(copy _1, move _67) -> [return: bb51, unwind unreachable];"###⟩,
    ⟨[r###"_64 = move ((_59 as Break).0: std::result::Result<!, clap::error::Error>);"###], r###"_0 = <Result<Cli, clap::error::Error> as FromResidual<Result<!, clap::error::Error>>>::from_residual(copy _64) -> [return: bb50, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb70, unwind unreachable];"###⟩,
    ⟨[r###"_69 = const "output";"###], r###"_68 = ArgMatches::remove_one::<PathBuf>(copy _1, move _69) -> [return: bb52, unwind unreachable];"###⟩,
    ⟨[r###"_73 = const "emit_dot";"###], r###"_72 = ArgMatches::remove_one::<bool>(copy _1, move _73) -> [return: bb53, unwind unreachable];"###⟩,
    ⟨[], r###"_71 = Option::<bool>::ok_or_else::<clap::error::Error, {closure@src/main.rs:126:15: 126:19}>(move _72, const ZeroSized: {closure@src/main.rs:126:15: 126:19}) -> [return: bb54, unwind unreachable];"###⟩,
    ⟨[], r###"_70 = <Result<bool, clap::error::Error> as Try>::branch(move _71) -> [return: bb55, unwind unreachable];"###⟩,
    ⟨[r###"_74 = discriminant(_70);"###], r###"switchInt(move _74) -> [0: bb56, 1: bb57, otherwise: bb10];"###⟩,
    ⟨[r###"_76 = copy ((_70 as Continue).0: bool);"###, r###"_81 = &(*_1);"###], r###"_80 = ArgMatches::subcommand_name(move _81) -> [return: bb58, unwind unreachable];"###⟩,
    ⟨[r###"_75 = move ((_70 as Break).0: std::result::Result<!, clap::error::Error>);"###], r###"_0 = <Result<Cli, clap::error::Error> as FromResidual<Result<!, clap::error::Error>>>::from_residual(copy _75) -> [return: bb68, unwind unreachable];"###⟩,
    ⟨[], r###"_79 = Option::<&str>::map::<bool, for<'a> fn(&'a str) -> bool {<Command as Subcommand>::has_subcommand}>(move _80, <Command as Subcommand>::has_subcommand) -> [return: bb59, unwind unreachable];"###⟩,
    ⟨[], r###"_78 = Option::<bool>::unwrap_or(move _79, const false) -> [return: bb60, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _78) -> [0: bb66, otherwise: bb61];"###⟩,
    ⟨[], r###"_83 = <Command as FromArgMatches>::from_arg_matches_mut(copy _1) -> [return: bb62, unwind unreachable];"###⟩,
    ⟨[], r###"_82 = <Result<Command, clap::error::Error> as Try>::branch(move _83) -> [return: bb63, unwind unreachable];"###⟩,
    ⟨[r###"_84 = discriminant(_82);"###], r###"switchInt(move _84) -> [0: bb64, 1: bb65, otherwise: bb10];"###⟩,
    ⟨[r###"_86 = move ((_82 as Continue).0: Command);"###, r###"_77 = Option::<Command>::Some(copy _86);"###], r###"goto -> bb67;"###⟩,
    ⟨[r###"_85 = move ((_82 as Break).0: std::result::Result<!, clap::error::Error>);"###], r###"_0 = <Result<Cli, clap::error::Error> as FromResidual<Result<!, clap::error::Error>>>::from_residual(copy _85) -> [return: bb68, unwind unreachable];"###⟩,
    ⟨[r###"_77 = Option::<Command>::None;"###], r###"goto -> bb67;"###⟩,
    ⟨[r###"_2 = Cli { config: move _3, alphabet: move _5, max_product_states: move _7, timeout_ms: move _9, max_repeat: move _11, dot_matches_newline: move _13, json: copy _21, stats: copy _28, print_config: copy _35, fail_on: copy _42, ci_exit_code: move _43, backend: copy _51, orientation: copy _58, abstraction_inner: copy _65, draw: move _66, output: move _68, emit_dot: copy _76, command: move _77 };"###, r###"_0 = Result::<Cli, clap::error::Error>::Ok(copy _2);"###], r###"goto -> bb70;"###⟩,
    ⟨[], r###"drop(_68) -> [return: bb69, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb70, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli933 : Body :=
  ⟨933, 937, 945, r###"fn <impl at src/main.rs:21:17: 21:23>::from_arg_matches_mut::{closure#0}(_1: {closure@src/main.rs:71:11: 71:15}) -> clap::error::Error {"###, 1, [
    ⟨[r###"_2 = MissingRequiredArgument;"###], r###"_0 = clap::error::Error::raw::<&str>(move _2, const "the following required argument was not provided: json") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli954 : Body :=
  ⟨954, 958, 966, r###"fn <impl at src/main.rs:21:17: 21:23>::from_arg_matches_mut::{closure#1}(_1: {closure@src/main.rs:75:12: 75:16}) -> clap::error::Error {"###, 1, [
    ⟨[r###"_2 = MissingRequiredArgument;"###], r###"_0 = clap::error::Error::raw::<&str>(move _2, const "the following required argument was not provided: stats") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli975 : Body :=
  ⟨975, 979, 987, r###"fn <impl at src/main.rs:21:17: 21:23>::from_arg_matches_mut::{closure#2}(_1: {closure@src/main.rs:79:19: 79:23}) -> clap::error::Error {"###, 1, [
    ⟨[r###"_2 = MissingRequiredArgument;"###], r###"_0 = clap::error::Error::raw::<&str>(move _2, const "the following required argument was not provided: print_config") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli996 : Body :=
  ⟨996, 1000, 1008, r###"fn <impl at src/main.rs:21:17: 21:23>::from_arg_matches_mut::{closure#3}(_1: {closure@src/main.rs:83:14: 83:20}) -> clap::error::Error {"###, 1, [
    ⟨[r###"_2 = MissingRequiredArgument;"###], r###"_0 = clap::error::Error::raw::<&str>(move _2, const "the following required argument was not provided: fail_on") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli1017 : Body :=
  ⟨1017, 1021, 1029, r###"fn <impl at src/main.rs:21:17: 21:23>::from_arg_matches_mut::{closure#4}(_1: {closure@src/main.rs:93:14: 93:24}) -> clap::error::Error {"###, 1, [
    ⟨[r###"_2 = MissingRequiredArgument;"###], r###"_0 = clap::error::Error::raw::<&str>(move _2, const "the following required argument was not provided: backend") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli1038 : Body :=
  ⟨1038, 1042, 1050, r###"fn <impl at src/main.rs:21:17: 21:23>::from_arg_matches_mut::{closure#5}(_1: {closure@src/main.rs:100:18: 100:32}) -> clap::error::Error {"###, 1, [
    ⟨[r###"_2 = MissingRequiredArgument;"###], r###"_0 = clap::error::Error::raw::<&str>(move _2, const "the following required argument was not provided: orientation") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli1059 : Body :=
  ⟨1059, 1063, 1071, r###"fn <impl at src/main.rs:21:17: 21:23>::from_arg_matches_mut::{closure#6}(_1: {closure@src/main.rs:111:24: 111:43}) -> clap::error::Error {"###, 1, [
    ⟨[r###"_2 = MissingRequiredArgument;"###], r###"_0 = clap::error::Error::raw::<&str>(move _2, const "the following required argument was not provided: abstraction_inner") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli1081 : Body :=
  ⟨1081, 1085, 1093, r###"fn <impl at src/main.rs:21:17: 21:23>::from_arg_matches_mut::{closure#7}(_1: {closure@src/main.rs:126:15: 126:19}) -> clap::error::Error {"###, 1, [
    ⟨[r###"_2 = MissingRequiredArgument;"###], r###"_0 = clap::error::Error::raw::<&str>(move _2, const "the following required argument was not provided: emit_dot") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli2310 : Body :=
  ⟨2310, 2314, 2322, r###"fn <impl at src/main.rs:21:17: 21:23>::group_id() -> Option<Id> {"###, 1, [
    ⟨[], r###"_1 = <Id as From<&str>>::from(const "Cli") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<Id>::Some(move _1);"###], r###"return;"###⟩]⟩

def cli2328 : Body :=
  ⟨2328, 3028, 4115, r###"fn <impl at src/main.rs:21:17: 21:23>::augment_args(_1: clap::Command) -> clap::Command {"###, 1, [
    ⟨[], r###"_5 = ArgGroup::new::<&str>(const "Cli") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = ArgGroup::multiple(move _5, const true) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = <Id as From<&str>>::from(const "config") -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_8 = <Id as From<&str>>::from(const "alphabet") -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_9 = <Id as From<&str>>::from(const "max_product_states") -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"_10 = <Id as From<&str>>::from(const "timeout_ms") -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = <Id as From<&str>>::from(const "max_repeat") -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_12 = <Id as From<&str>>::from(const "dot_matches_newline") -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"_13 = <Id as From<&str>>::from(const "json") -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = <Id as From<&str>>::from(const "stats") -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[], r###"_15 = <Id as From<&str>>::from(const "print_config") -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[], r###"_16 = <Id as From<&str>>::from(const "fail_on") -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"_17 = <Id as From<&str>>::from(const "ci_exit_code") -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[], r###"_18 = <Id as From<&str>>::from(const "backend") -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"_19 = <Id as From<&str>>::from(const "orientation") -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"_20 = <Id as From<&str>>::from(const "abstraction_inner") -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[], r###"_21 = <Id as From<&str>>::from(const "draw") -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[], r###"_22 = <Id as From<&str>>::from(const "output") -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[], r###"_23 = <Id as From<&str>>::from(const "emit_dot") -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_6 = [move _7, move _8, move _9, move _10, move _11, move _12, move _13, move _14, move _15, move _16, move _17, move _18, move _19, move _20, move _21, move _22, move _23];"###], r###"_3 = ArgGroup::args::<Id, [Id; 17]>(move _4, copy _6) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[], r###"_2 = clap::Command::group::<ArgGroup>(copy _1, move _3) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[], r###"_28 = Arg::new::<&str>(const "config") -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[], r###"_27 = Arg::value_name::<&str>(move _28, const "CONFIG") -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[], r###"_30 = clap::builder::_infer_ValueParser_for::<PathBuf>::new() -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_37 = &_30;"###, r###"_36 = &_37;"###, r###"_35 = &_36;"###, r###"_34 = &_35;"###, r###"_33 = &_34;"###, r###"_32 = &_33;"###, r###"_31 = &_32;"###], r###"_29 = <&&&&&&clap::builder::_infer_ValueParser_for<PathBuf> as clap::builder::impl_prelude::_impls_ValueParserFactory>::value_parser(move _31) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"_26 = Arg::value_parser::<ValueParser>(move _27, move _29) -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[r###"_38 = Set;"###], r###"_25 = Arg::action::<ArgAction>(move _26, move _38) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[], r###"_42 = Arg::help::<&str>(copy _25, const "TOML configuration file. If omitted, ./regexrel.toml is loaded when present") -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_43 = Option::<&str>::None;"###], r###"_41 = Arg::long_help::<Option<&str>>(move _42, move _43) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[], r###"_40 = Arg::long::<&str>(move _41, const "config") -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[], r###"_39 = Arg::global(move _40, const true) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"_24 = clap::Command::arg::<Arg>(copy _2, copy _39) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[], r###"_48 = Arg::new::<&str>(const "alphabet") -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[], r###"_47 = Arg::value_name::<&str>(move _48, const "ALPHABET") -> [return: bb34, unwind unreachable];"###⟩,
    ⟨[], r###"_50 = clap::builder::_infer_ValueParser_for::<AlphabetArg>::new() -> [return: bb35, unwind unreachable];"###⟩,
    ⟨[r###"_56 = &_50;"###, r###"_55 = &_56;"###, r###"_54 = &_55;"###, r###"_53 = &_54;"###, r###"_52 = &_53;"###, r###"_51 = &_52;"###], r###"_49 = <&&&&&clap::builder::_infer_ValueParser_for<AlphabetArg> as clap::builder::impl_prelude::_impls_ValueEnum>::value_parser(copy _51) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[], r###"_46 = Arg::value_parser::<EnumValueParser<AlphabetArg>>(move _47, const EnumValueParser::<AlphabetArg>(PhantomData::<AlphabetArg>)) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[r###"_57 = Set;"###], r###"_45 = Arg::action::<ArgAction>(move _46, move _57) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨[], r###"_61 = Arg::help::<&str>(copy _45, const "Alphabet used by dot and negated classes") -> [return: bb39, unwind unreachable];"###⟩,
    ⟨[r###"_62 = Option::<&str>::None;"###], r###"_60 = Arg::long_help::<Option<&str>>(move _61, move _62) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[], r###"_59 = Arg::long::<&str>(move _60, const "alphabet") -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[], r###"_58 = Arg::global(move _59, const true) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨[], r###"_44 = clap::Command::arg::<Arg>(copy _24, copy _58) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[], r###"_67 = Arg::new::<&str>(const "max_product_states") -> [return: bb44, unwind unreachable];"###⟩,
    ⟨[], r###"_66 = Arg::value_name::<&str>(move _67, const "MAX_PRODUCT_STATES") -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[], r###"_69 = clap::builder::_infer_ValueParser_for::<usize>::new() -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[r###"_75 = &_69;"###, r###"_74 = &_75;"###, r###"_73 = &_74;"###, r###"_72 = &_73;"###, r###"_71 = &_72;"###, r###"_70 = &_71;"###, r###"_385 = no_retag copy (*_70);"###, r###"_386 = no_retag copy (*_385);"###, r###"_387 = no_retag copy (*_386);"###, r###"_388 = no_retag copy (*_387);"###, r###"_389 = no_retag copy (*_388);"###], r###"_68 = <clap::builder::_infer_ValueParser_for<usize> as clap::builder::impl_prelude::_impls_FromStr>::value_parser(copy _389) -> [return: bb47, unwind unreachable];"###⟩,
    ⟨[], r###"_65 = Arg::value_parser::<clap::builder::_AnonymousValueParser>(move _66, move _68) -> [return: bb48, unwind unreachable];"###⟩,
    ⟨[r###"_76 = Set;"###], r###"_64 = Arg::action::<ArgAction>(move _65, move _76) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨[], r###"_80 = Arg::help::<&str>(copy _64, const "Maximum number of on-the-fly product states") -> [return: bb50, unwind unreachable];"###⟩,
    ⟨[r###"_81 = Option::<&str>::None;"###], r###"_79 = Arg::long_help::<Option<&str>>(move _80, move _81) -> [return: bb51, unwind unreachable];"###⟩,
    ⟨[], r###"_78 = Arg::long::<&str>(move _79, const "max-states") -> [return: bb52, unwind unreachable];"###⟩,
    ⟨[], r###"_77 = Arg::global(move _78, const true) -> [return: bb53, unwind unreachable];"###⟩,
    ⟨[], r###"_63 = clap::Command::arg::<Arg>(copy _44, copy _77) -> [return: bb54, unwind unreachable];"###⟩,
    ⟨[], r###"_86 = Arg::new::<&str>(const "timeout_ms") -> [return: bb55, unwind unreachable];"###⟩,
    ⟨[], r###"_85 = Arg::value_name::<&str>(move _86, const "TIMEOUT_MS") -> [return: bb56, unwind unreachable];"###⟩,
    ⟨[], r###"_88 = clap::builder::_infer_ValueParser_for::<u64>::new() -> [return: bb57, unwind unreachable];"###⟩,
    ⟨[r###"_95 = &_88;"###, r###"_94 = &_95;"###, r###"_93 = &_94;"###, r###"_92 = &_93;"###, r###"_91 = &_92;"###, r###"_90 = &_91;"###, r###"_89 = &_90;"###], r###"_87 = <&&&&&&clap::builder::_infer_ValueParser_for<u64> as clap::builder::impl_prelude::_impls_ValueParserFactory>::value_parser(move _89) -> [return: bb58, unwind unreachable];"###⟩,
    ⟨[], r###"_84 = Arg::value_parser::<RangedU64ValueParser>(move _85, move _87) -> [return: bb59, unwind unreachable];"###⟩,
    ⟨[r###"_96 = Set;"###], r###"_83 = Arg::action::<ArgAction>(move _84, move _96) -> [return: bb60, unwind unreachable];"###⟩,
    ⟨[], r###"_100 = Arg::help::<&str>(copy _83, const "Analysis timeout in milliseconds") -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[r###"_101 = Option::<&str>::None;"###], r###"_99 = Arg::long_help::<Option<&str>>(move _100, move _101) -> [return: bb62, unwind unreachable];"###⟩,
    ⟨[], r###"_98 = Arg::long::<&str>(move _99, const "timeout-ms") -> [return: bb63, unwind unreachable];"###⟩,
    ⟨[], r###"_97 = Arg::global(move _98, const true) -> [return: bb64, unwind unreachable];"###⟩,
    ⟨[], r###"_82 = clap::Command::arg::<Arg>(copy _63, copy _97) -> [return: bb65, unwind unreachable];"###⟩,
    ⟨[], r###"_106 = Arg::new::<&str>(const "max_repeat") -> [return: bb66, unwind unreachable];"###⟩,
    ⟨[], r###"_105 = Arg::value_name::<&str>(move _106, const "MAX_REPEAT") -> [return: bb67, unwind unreachable];"###⟩,
    ⟨[], r###"_108 = clap::builder::_infer_ValueParser_for::<usize>::new() -> [return: bb68, unwind unreachable];"###⟩,
    ⟨[r###"_114 = &_108;"###, r###"_113 = &_114;"###, r###"_112 = &_113;"###, r###"_111 = &_112;"###, r###"_110 = &_111;"###, r###"_109 = &_110;"###, r###"_390 = no_retag copy (*_109);"###, r###"_391 = no_retag copy (*_390);"###, r###"_392 = no_retag copy (*_391);"###, r###"_393 = no_retag copy (*_392);"###, r###"_394 = no_retag copy (*_393);"###], r###"_107 = <clap::builder::_infer_ValueParser_for<usize> as clap::builder::impl_prelude::_impls_FromStr>::value_parser(copy _394) -> [return: bb69, unwind unreachable];"###⟩,
    ⟨[], r###"_104 = Arg::value_parser::<clap::builder::_AnonymousValueParser>(move _105, move _107) -> [return: bb70, unwind unreachable];"###⟩,
    ⟨[r###"_115 = Set;"###], r###"_103 = Arg::action::<ArgAction>(move _104, move _115) -> [return: bb71, unwind unreachable];"###⟩,
    ⟨[], r###"_119 = Arg::help::<&str>(copy _103, const "Maximum accepted explicit repetition bound") -> [return: bb72, unwind unreachable];"###⟩,
    ⟨[r###"_120 = Option::<&str>::None;"###], r###"_118 = Arg::long_help::<Option<&str>>(move _119, move _120) -> [return: bb73, unwind unreachable];"###⟩,
    ⟨[], r###"_117 = Arg::long::<&str>(move _118, const "max-repeat") -> [return: bb74, unwind unreachable];"###⟩,
    ⟨[], r###"_116 = Arg::global(move _117, const true) -> [return: bb75, unwind unreachable];"###⟩,
    ⟨[], r###"_102 = clap::Command::arg::<Arg>(copy _82, copy _116) -> [return: bb76, unwind unreachable];"###⟩,
    ⟨[], r###"_125 = Arg::new::<&str>(const "dot_matches_newline") -> [return: bb77, unwind unreachable];"###⟩,
    ⟨[], r###"_124 = Arg::value_name::<&str>(move _125, const "DOT_MATCHES_NEWLINE") -> [return: bb78, unwind unreachable];"###⟩,
    ⟨[], r###"_127 = clap::builder::_infer_ValueParser_for::<bool>::new() -> [return: bb79, unwind unreachable];"###⟩,
    ⟨[r###"_134 = &_127;"###, r###"_133 = &_134;"###, r###"_132 = &_133;"###, r###"_131 = &_132;"###, r###"_130 = &_131;"###, r###"_129 = &_130;"###, r###"_128 = &_129;"###], r###"_126 = <&&&&&&clap::builder::_infer_ValueParser_for<bool> as clap::builder::impl_prelude::_impls_ValueParserFactory>::value_parser(move _128) -> [return: bb80, unwind unreachable];"###⟩,
    ⟨[], r###"_123 = Arg::value_parser::<ValueParser>(move _124, move _126) -> [return: bb81, unwind unreachable];"###⟩,
    ⟨[r###"_135 = Set;"###], r###"_122 = Arg::action::<ArgAction>(move _123, move _135) -> [return: bb82, unwind unreachable];"###⟩,
    ⟨[], r###"_139 = Arg::help::<&str>(copy _122, const "Whether '.' includes newline. Pass true or false") -> [return: bb83, unwind unreachable];"###⟩,
    ⟨[r###"_140 = Option::<&str>::None;"###], r###"_138 = Arg::long_help::<Option<&str>>(move _139, move _140) -> [return: bb84, unwind unreachable];"###⟩,
    ⟨[], r###"_137 = Arg::long::<&str>(move _138, const "dot-matches-newline") -> [return: bb85, unwind unreachable];"###⟩,
    ⟨[], r###"_136 = Arg::global(move _137, const true) -> [return: bb86, unwind unreachable];"###⟩,
    ⟨[], r###"_121 = clap::Command::arg::<Arg>(copy _102, copy _136) -> [return: bb87, unwind unreachable];"###⟩,
    ⟨[], r###"_146 = Arg::new::<&str>(const "json") -> [return: bb88, unwind unreachable];"###⟩,
    ⟨[], r###"_145 = Arg::value_name::<&str>(move _146, const "JSON") -> [return: bb89, unwind unreachable];"###⟩,
    ⟨[r###"_148 = const <Cli as clap::Args>::augment_args::promoted[7];"###], r###"_147 = ArgAction::takes_values(move _148) -> [return: bb90, unwind unreachable];"###⟩,
    ⟨[], r###"_144 = Arg::required(move _145, move _147) -> [return: bb91, unwind unreachable];"###⟩,
    ⟨[], r###"_150 = clap::builder::_infer_ValueParser_for::<bool>::new() -> [return: bb92, unwind unreachable];"###⟩,
    ⟨[r###"_157 = &_150;"###, r###"_156 = &_157;"###, r###"_155 = &_156;"###, r###"_154 = &_155;"###, r###"_153 = &_154;"###, r###"_152 = &_153;"###, r###"_151 = &_152;"###], r###"_149 = <&&&&&&clap::builder::_infer_ValueParser_for<bool> as clap::builder::impl_prelude::_impls_ValueParserFactory>::value_parser(move _151) -> [return: bb93, unwind unreachable];"###⟩,
    ⟨[], r###"_143 = Arg::value_parser::<ValueParser>(move _144, move _149) -> [return: bb94, unwind unreachable];"###⟩,
    ⟨[r###"_158 = SetTrue;"###], r###"_142 = Arg::action::<ArgAction>(move _143, move _158) -> [return: bb95, unwind unreachable];"###⟩,
    ⟨[], r###"_162 = Arg::help::<&str>(copy _142, const "Emit the versioned machine-readable report") -> [return: bb96, unwind unreachable];"###⟩,
    ⟨[r###"_163 = Option::<&str>::None;"###], r###"_161 = Arg::long_help::<Option<&str>>(move _162, move _163) -> [return: bb97, unwind unreachable];"###⟩,
    ⟨[], r###"_160 = Arg::long::<&str>(move _161, const "json") -> [return: bb98, unwind unreachable];"###⟩,
    ⟨[], r###"_159 = Arg::global(move _160, const true) -> [return: bb99, unwind unreachable];"###⟩,
    ⟨[], r###"_141 = clap::Command::arg::<Arg>(copy _121, copy _159) -> [return: bb100, unwind unreachable];"###⟩,
    ⟨[], r###"_169 = Arg::new::<&str>(const "stats") -> [return: bb101, unwind unreachable];"###⟩,
    ⟨[], r###"_168 = Arg::value_name::<&str>(move _169, const "STATS") -> [return: bb102, unwind unreachable];"###⟩,
    ⟨[r###"_171 = const <Cli as clap::Args>::augment_args::promoted[6];"###], r###"_170 = ArgAction::takes_values(move _171) -> [return: bb103, unwind unreachable];"###⟩,
    ⟨[], r###"_167 = Arg::required(move _168, move _170) -> [return: bb104, unwind unreachable];"###⟩,
    ⟨[], r###"_173 = clap::builder::_infer_ValueParser_for::<bool>::new() -> [return: bb105, unwind unreachable];"###⟩,
    ⟨[r###"_180 = &_173;"###, r###"_179 = &_180;"###, r###"_178 = &_179;"###, r###"_177 = &_178;"###, r###"_176 = &_177;"###, r###"_175 = &_176;"###, r###"_174 = &_175;"###], r###"_172 = <&&&&&&clap::builder::_infer_ValueParser_for<bool> as clap::builder::impl_prelude::_impls_ValueParserFactory>::value_parser(move _174) -> [return: bb106, unwind unreachable];"###⟩,
    ⟨[], r###"_166 = Arg::value_parser::<ValueParser>(move _167, move _172) -> [return: bb107, unwind unreachable];"###⟩,
    ⟨[r###"_181 = SetTrue;"###], r###"_165 = Arg::action::<ArgAction>(move _166, move _181) -> [return: bb108, unwind unreachable];"###⟩,
    ⟨[], r###"_185 = Arg::help::<&str>(copy _165, const "Include automata and timing statistics in text output") -> [return: bb109, unwind unreachable];"###⟩,
    ⟨[r###"_186 = Option::<&str>::None;"###], r###"_184 = Arg::long_help::<Option<&str>>(move _185, move _186) -> [return: bb110, unwind unreachable];"###⟩,
    ⟨[], r###"_183 = Arg::long::<&str>(move _184, const "stats") -> [return: bb111, unwind unreachable];"###⟩,
    ⟨[], r###"_182 = Arg::global(move _183, const true) -> [return: bb112, unwind unreachable];"###⟩,
    ⟨[], r###"_164 = clap::Command::arg::<Arg>(copy _141, copy _182) -> [return: bb113, unwind unreachable];"###⟩,
    ⟨[], r###"_192 = Arg::new::<&str>(const "print_config") -> [return: bb114, unwind unreachable];"###⟩,
    ⟨[], r###"_191 = Arg::value_name::<&str>(move _192, const "PRINT_CONFIG") -> [return: bb115, unwind unreachable];"###⟩,
    ⟨[r###"_194 = const <Cli as clap::Args>::augment_args::promoted[5];"###], r###"_193 = ArgAction::takes_values(move _194) -> [return: bb116, unwind unreachable];"###⟩,
    ⟨[], r###"_190 = Arg::required(move _191, move _193) -> [return: bb117, unwind unreachable];"###⟩,
    ⟨[], r###"_196 = clap::builder::_infer_ValueParser_for::<bool>::new() -> [return: bb118, unwind unreachable];"###⟩,
    ⟨[r###"_203 = &_196;"###, r###"_202 = &_203;"###, r###"_201 = &_202;"###, r###"_200 = &_201;"###, r###"_199 = &_200;"###, r###"_198 = &_199;"###, r###"_197 = &_198;"###], r###"_195 = <&&&&&&clap::builder::_infer_ValueParser_for<bool> as clap::builder::impl_prelude::_impls_ValueParserFactory>::value_parser(move _197) -> [return: bb119, unwind unreachable];"###⟩,
    ⟨[], r###"_189 = Arg::value_parser::<ValueParser>(move _190, move _195) -> [return: bb120, unwind unreachable];"###⟩,
    ⟨[r###"_204 = SetTrue;"###], r###"_188 = Arg::action::<ArgAction>(move _189, move _204) -> [return: bb121, unwind unreachable];"###⟩,
    ⟨[], r###"_208 = Arg::help::<&str>(copy _188, const "Print the effective configuration before analysis, or by itself") -> [return: bb122, unwind unreachable];"###⟩,
    ⟨[r###"_209 = Option::<&str>::None;"###], r###"_207 = Arg::long_help::<Option<&str>>(move _208, move _209) -> [return: bb123, unwind unreachable];"###⟩,
    ⟨[], r###"_206 = Arg::long::<&str>(move _207, const "print-config") -> [return: bb124, unwind unreachable];"###⟩,
    ⟨[], r###"_205 = Arg::global(move _206, const true) -> [return: bb125, unwind unreachable];"###⟩,
    ⟨[], r###"_187 = clap::Command::arg::<Arg>(copy _164, copy _205) -> [return: bb126, unwind unreachable];"###⟩,
    ⟨[], r###"_215 = Arg::new::<&str>(const "fail_on") -> [return: bb127, unwind unreachable];"###⟩,
    ⟨[], r###"_214 = Arg::value_name::<&str>(move _215, const "FAIL_ON") -> [return: bb128, unwind unreachable];"###⟩,
    ⟨[r###"_216 = const false;"###], r###"_213 = Arg::required(move _214, move _216) -> [return: bb129, unwind unreachable];"###⟩,
    ⟨[], r###"_218 = clap::builder::_infer_ValueParser_for::<FailOn>::new() -> [return: bb130, unwind unreachable];"###⟩,
    ⟨[r###"_224 = &_218;"###, r###"_223 = &_224;"###, r###"_222 = &_223;"###, r###"_221 = &_222;"###, r###"_220 = &_221;"###, r###"_219 = &_220;"###], r###"_217 = <&&&&&clap::builder::_infer_ValueParser_for<FailOn> as clap::builder::impl_prelude::_impls_ValueEnum>::value_parser(copy _219) -> [return: bb131, unwind unreachable];"###⟩,
    ⟨[], r###"_212 = Arg::value_parser::<EnumValueParser<FailOn>>(move _213, const EnumValueParser::<FailOn>(PhantomData::<FailOn>)) -> [return: bb132, unwind unreachable];"###⟩,
    ⟨[r###"_225 = Set;"###], r###"_211 = Arg::action::<ArgAction>(move _212, move _225) -> [return: bb133, unwind unreachable];"###⟩,
    ⟨[], r###"_230 = Arg::help::<&str>(copy _211, const "CI policy controlling when an otherwise successful run exits nonzero") -> [return: bb134, unwind unreachable];"###⟩,
    ⟨[r###"_231 = Option::<&str>::None;"###], r###"_229 = Arg::long_help::<Option<&str>>(move _230, move _231) -> [return: bb135, unwind unreachable];"###⟩,
    ⟨[], r###"_228 = Arg::long::<&str>(move _229, const "fail-on") -> [return: bb136, unwind unreachable];"###⟩,
    ⟨[], r###"_227 = Arg::default_value::<&str>(move _228, const "never") -> [return: bb137, unwind unreachable];"###⟩,
    ⟨[], r###"_226 = Arg::global(move _227, const true) -> [return: bb138, unwind unreachable];"###⟩,
    ⟨[], r###"_210 = clap::Command::arg::<Arg>(copy _187, copy _226) -> [return: bb139, unwind unreachable];"###⟩,
    ⟨[], r###"_236 = Arg::new::<&str>(const "ci_exit_code") -> [return: bb140, unwind unreachable];"###⟩,
    ⟨[], r###"_235 = Arg::value_name::<&str>(move _236, const "CI_EXIT_CODE") -> [return: bb141, unwind unreachable];"###⟩,
    ⟨[], r###"_238 = clap::builder::_infer_ValueParser_for::<i32>::new() -> [return: bb142, unwind unreachable];"###⟩,
    ⟨[r###"_245 = &_238;"###, r###"_244 = &_245;"###, r###"_243 = &_244;"###, r###"_242 = &_243;"###, r###"_241 = &_242;"###, r###"_240 = &_241;"###, r###"_239 = &_240;"###], r###"_237 = <&&&&&&clap::builder::_infer_ValueParser_for<i32> as clap::builder::impl_prelude::_impls_ValueParserFactory>::value_parser(move _239) -> [return: bb143, unwind unreachable];"###⟩,
    ⟨[], r###"_234 = Arg::value_parser::<RangedI64ValueParser<i32>>(move _235, move _237) -> [return: bb144, unwind unreachable];"###⟩,
    ⟨[r###"_246 = Set;"###], r###"_233 = Arg::action::<ArgAction>(move _234, move _246) -> [return: bb145, unwind unreachable];"###⟩,
    ⟨[], r###"_250 = Arg::help::<&str>(copy _233, const "Nonzero exit code used when --fail-on triggers") -> [return: bb146, unwind unreachable];"###⟩,
    ⟨[r###"_251 = Option::<&str>::None;"###], r###"_249 = Arg::long_help::<Option<&str>>(move _250, move _251) -> [return: bb147, unwind unreachable];"###⟩,
    ⟨[], r###"_248 = Arg::long::<&str>(move _249, const "ci-exit-code") -> [return: bb148, unwind unreachable];"###⟩,
    ⟨[], r###"_247 = Arg::global(move _248, const true) -> [return: bb149, unwind unreachable];"###⟩,
    ⟨[], r###"_232 = clap::Command::arg::<Arg>(copy _210, copy _247) -> [return: bb150, unwind unreachable];"###⟩,
    ⟨[], r###"_257 = Arg::new::<&str>(const "backend") -> [return: bb151, unwind unreachable];"###⟩,
    ⟨[], r###"_256 = Arg::value_name::<&str>(move _257, const "BACKEND") -> [return: bb152, unwind unreachable];"###⟩,
    ⟨[r###"_258 = const false;"###], r###"_255 = Arg::required(move _256, move _258) -> [return: bb153, unwind unreachable];"###⟩,
    ⟨[], r###"_260 = clap::builder::_infer_ValueParser_for::<BackendArg>::new() -> [return: bb154, unwind unreachable];"###⟩,
    ⟨[r###"_266 = &_260;"###, r###"_265 = &_266;"###, r###"_264 = &_265;"###, r###"_263 = &_264;"###, r###"_262 = &_263;"###, r###"_261 = &_262;"###], r###"_259 = <&&&&&clap::builder::_infer_ValueParser_for<BackendArg> as clap::builder::impl_prelude::_impls_ValueEnum>::value_parser(copy _261) -> [return: bb155, unwind unreachable];"###⟩,
    ⟨[], r###"_254 = Arg::value_parser::<EnumValueParser<BackendArg>>(move _255, const EnumValueParser::<BackendArg>(PhantomData::<BackendArg>)) -> [return: bb156, unwind unreachable];"###⟩,
    ⟨[r###"_267 = Set;"###], r###"_253 = Arg::action::<ArgAction>(move _254, move _267) -> [return: bb157, unwind unreachable];"###⟩,
    ⟨[], r###"_272 = Arg::help::<&str>(copy _253, const "Analysis engine to use. All backends implement the same regular subset and agree on every verdict; this exists to let them be cross-checked against each other, and as a size/technique tradeoff for advanced use") -> [return: bb158, unwind unreachable];"###⟩,
    ⟨[r###"_273 = Option::<&str>::None;"###], r###"_271 = Arg::long_help::<Option<&str>>(move _272, move _273) -> [return: bb159, unwind unreachable];"###⟩,
    ⟨[], r###"_270 = Arg::long::<&str>(move _271, const "backend") -> [return: bb160, unwind unreachable];"###⟩,
    ⟨[], r###"_269 = Arg::default_value::<&str>(move _270, const "automata") -> [return: bb161, unwind unreachable];"###⟩,
    ⟨[], r###"_268 = Arg::global(move _269, const true) -> [return: bb162, unwind unreachable];"###⟩,
    ⟨[], r###"_252 = clap::Command::arg::<Arg>(copy _232, copy _268) -> [return: bb163, unwind unreachable];"###⟩,
    ⟨[], r###"_279 = Arg::new::<&str>(const "orientation") -> [return: bb164, unwind unreachable];"###⟩,
    ⟨[], r###"_278 = Arg::value_name::<&str>(move _279, const "ORIENTATION") -> [return: bb165, unwind unreachable];"###⟩,
    ⟨[r###"_280 = const false;"###], r###"_277 = Arg::required(move _278, move _280) -> [return: bb166, unwind unreachable];"###⟩,
    ⟨[], r###"_282 = clap::builder::_infer_ValueParser_for::<OrientationArg>::new() -> [return: bb167, unwind unreachable];"###⟩,
    ⟨[r###"_288 = &_282;"###, r###"_287 = &_288;"###, r###"_286 = &_287;"###, r###"_285 = &_286;"###, r###"_284 = &_285;"###, r###"_283 = &_284;"###], r###"_281 = <&&&&&clap::builder::_infer_ValueParser_for<OrientationArg> as clap::builder::impl_prelude::_impls_ValueEnum>::value_parser(copy _283) -> [return: bb168, unwind unreachable];"###⟩,
    ⟨[], r###"_276 = Arg::value_parser::<EnumValueParser<OrientationArg>>(move _277, const EnumValueParser::<OrientationArg>(PhantomData::<OrientationArg>)) -> [return: bb169, unwind unreachable];"###⟩,
    ⟨[r###"_289 = Set;"###], r###"_275 = Arg::action::<ArgAction>(move _276, move _289) -> [return: bb170, unwind unreachable];"###⟩,
    ⟨[], r###"_294 = Arg::help::<&str>(copy _275, const "Direction in which the selected backend analyzes the language(s). `forward` is historical behavior; `reversed` reverses the regular languages before dispatch; `auto` probes both directions for binary relations and continues in the cheaper direction") -> [return: bb171, unwind unreachable];"###⟩,
    ⟨[r###"_295 = Option::<&str>::None;"###], r###"_293 = Arg::long_help::<Option<&str>>(move _294, move _295) -> [return: bb172, unwind unreachable];"###⟩,
    ⟨[], r###"_292 = Arg::long::<&str>(move _293, const "orientation") -> [return: bb173, unwind unreachable];"###⟩,
    ⟨[], r###"_291 = Arg::default_value::<&str>(move _292, const "forward") -> [return: bb174, unwind unreachable];"###⟩,
    ⟨[], r###"_290 = Arg::global(move _291, const true) -> [return: bb175, unwind unreachable];"###⟩,
    ⟨[], r###"_274 = clap::Command::arg::<Arg>(copy _252, copy _290) -> [return: bb176, unwind unreachable];"###⟩,
    ⟨[], r###"_301 = Arg::new::<&str>(const "abstraction_inner") -> [return: bb177, unwind unreachable];"###⟩,
    ⟨[], r###"_300 = Arg::value_name::<&str>(move _301, const "ABSTRACTION_INNER") -> [return: bb178, unwind unreachable];"###⟩,
    ⟨[r###"_302 = const false;"###], r###"_299 = Arg::required(move _300, move _302) -> [return: bb179, unwind unreachable];"###⟩,
    ⟨[], r###"_304 = clap::builder::_infer_ValueParser_for::<AbstractionInnerArg>::new() -> [return: bb180, unwind unreachable];"###⟩,
    ⟨[r###"_310 = &_304;"###, r###"_309 = &_310;"###, r###"_308 = &_309;"###, r###"_307 = &_308;"###, r###"_306 = &_307;"###, r###"_305 = &_306;"###], r###"_303 = <&&&&&clap::builder::_infer_ValueParser_for<AbstractionInnerArg> as clap::builder::impl_prelude::_impls_ValueEnum>::value_parser(copy _305) -> [return: bb181, unwind unreachable];"###⟩,
    ⟨[], r###"_298 = Arg::value_parser::<EnumValueParser<AbstractionInnerArg>>(move _299, const EnumValueParser::<AbstractionInnerArg>(PhantomData::<AbstractionInnerArg>)) -> [return: bb182, unwind unreachable];"###⟩,
    ⟨[r###"_311 = Set;"###], r###"_297 = Arg::action::<ArgAction>(move _298, move _311) -> [return: bb183, unwind unreachable];"###⟩,
    ⟨[], r###"_316 = Arg::help::<&str>(copy _297, const "Inner engine used by `--backend abstraction` for inclusion/equivalence CEGAR rounds and their concrete fallback. Overlap uses an exact minimum word shortcut followed by automata search. Ignored for other backends") -> [return: bb184, unwind unreachable];"###⟩,
    ⟨[r###"_317 = Option::<&str>::None;"###], r###"_315 = Arg::long_help::<Option<&str>>(move _316, move _317) -> [return: bb185, unwind unreachable];"###⟩,
    ⟨[], r###"_314 = Arg::long::<&str>(move _315, const "abstraction-inner") -> [return: bb186, unwind unreachable];"###⟩,
    ⟨[], r###"_313 = Arg::default_value::<&str>(move _314, const "automata") -> [return: bb187, unwind unreachable];"###⟩,
    ⟨[], r###"_312 = Arg::global(move _313, const true) -> [return: bb188, unwind unreachable];"###⟩,
    ⟨[], r###"_296 = clap::Command::arg::<Arg>(copy _274, copy _312) -> [return: bb189, unwind unreachable];"###⟩,
    ⟨[], r###"_322 = Arg::new::<&str>(const "draw") -> [return: bb190, unwind unreachable];"###⟩,
    ⟨[], r###"_321 = Arg::value_name::<&str>(move _322, const "DRAW") -> [return: bb191, unwind unreachable];"###⟩,
    ⟨[], r###"_324 = clap::builder::_infer_ValueParser_for::<DrawKindArg>::new() -> [return: bb192, unwind unreachable];"###⟩,
    ⟨[r###"_330 = &_324;"###, r###"_329 = &_330;"###, r###"_328 = &_329;"###, r###"_327 = &_328;"###, r###"_326 = &_327;"###, r###"_325 = &_326;"###], r###"_323 = <&&&&&clap::builder::_infer_ValueParser_for<DrawKindArg> as clap::builder::impl_prelude::_impls_ValueEnum>::value_parser(copy _325) -> [return: bb193, unwind unreachable];"###⟩,
    ⟨[], r###"_320 = Arg::value_parser::<EnumValueParser<DrawKindArg>>(move _321, const EnumValueParser::<DrawKindArg>(PhantomData::<DrawKindArg>)) -> [return: bb194, unwind unreachable];"###⟩,
    ⟨[r###"_331 = Set;"###], r###"_319 = Arg::action::<ArgAction>(move _320, move _331) -> [return: bb195, unwind unreachable];"###⟩,
    ⟨[], r###"_336 = Arg::help::<&str>(copy _319, const "Draw an automaton as a Graphviz PDF. Takes `nfa`, `dfa`, or `minimized`. Expects exactly one regex (not a relation query). Equivalent to the `draw` subcommand: `regexrel --draw nfa 'a+b'`") -> [return: bb196, unwind unreachable];"###⟩,
    ⟨[r###"_337 = Option::<&str>::None;"###], r###"_335 = Arg::long_help::<Option<&str>>(move _336, move _337) -> [return: bb197, unwind unreachable];"###⟩,
    ⟨[], r###"_334 = Arg::long::<&str>(move _335, const "draw") -> [return: bb198, unwind unreachable];"###⟩,
    ⟨[], r###"_333 = Arg::value_name::<&str>(move _334, const "KIND") -> [return: bb199, unwind unreachable];"###⟩,
    ⟨[], r###"_332 = Arg::global(move _333, const true) -> [return: bb200, unwind unreachable];"###⟩,
    ⟨[], r###"_318 = clap::Command::arg::<Arg>(copy _296, copy _332) -> [return: bb201, unwind unreachable];"###⟩,
    ⟨[], r###"_342 = Arg::new::<&str>(const "output") -> [return: bb202, unwind unreachable];"###⟩,
    ⟨[], r###"_341 = Arg::value_name::<&str>(move _342, const "OUTPUT") -> [return: bb203, unwind unreachable];"###⟩,
    ⟨[], r###"_344 = clap::builder::_infer_ValueParser_for::<PathBuf>::new() -> [return: bb204, unwind unreachable];"###⟩,
    ⟨[r###"_351 = &_344;"###, r###"_350 = &_351;"###, r###"_349 = &_350;"###, r###"_348 = &_349;"###, r###"_347 = &_348;"###, r###"_346 = &_347;"###, r###"_345 = &_346;"###], r###"_343 = <&&&&&&clap::builder::_infer_ValueParser_for<PathBuf> as clap::builder::impl_prelude::_impls_ValueParserFactory>::value_parser(move _345) -> [return: bb205, unwind unreachable];"###⟩,
    ⟨[], r###"_340 = Arg::value_parser::<ValueParser>(move _341, move _343) -> [return: bb206, unwind unreachable];"###⟩,
    ⟨[r###"_352 = Set;"###], r###"_339 = Arg::action::<ArgAction>(move _340, move _352) -> [return: bb207, unwind unreachable];"###⟩,
    ⟨[], r###"_357 = Arg::help::<&str>(copy _339, const "Output path for `--draw` (default: `<kind>.pdf`). A `.dot` suffix writes Graphviz source without invoking `dot`") -> [return: bb208, unwind unreachable];"###⟩,
    ⟨[r###"_358 = Option::<&str>::None;"###], r###"_356 = Arg::long_help::<Option<&str>>(move _357, move _358) -> [return: bb209, unwind unreachable];"###⟩,
    ⟨[], r###"_355 = Arg::short::<char>(move _356, const 'o') -> [return: bb210, unwind unreachable];"###⟩,
    ⟨[], r###"_354 = Arg::long::<&str>(move _355, const "output") -> [return: bb211, unwind unreachable];"###⟩,
    ⟨[], r###"_353 = Arg::global(move _354, const true) -> [return: bb212, unwind unreachable];"###⟩,
    ⟨[], r###"_338 = clap::Command::arg::<Arg>(copy _318, copy _353) -> [return: bb213, unwind unreachable];"###⟩,
    ⟨[], r###"_364 = Arg::new::<&str>(const "emit_dot") -> [return: bb214, unwind unreachable];"###⟩,
    ⟨[], r###"_363 = Arg::value_name::<&str>(move _364, const "EMIT_DOT") -> [return: bb215, unwind unreachable];"###⟩,
    ⟨[r###"_366 = const <Cli as clap::Args>::augment_args::promoted[0];"###], r###"_365 = ArgAction::takes_values(move _366) -> [return: bb216, unwind unreachable];"###⟩,
    ⟨[], r###"_362 = Arg::required(move _363, move _365) -> [return: bb217, unwind unreachable];"###⟩,
    ⟨[], r###"_368 = clap::builder::_infer_ValueParser_for::<bool>::new() -> [return: bb218, unwind unreachable];"###⟩,
    ⟨[r###"_375 = &_368;"###, r###"_374 = &_375;"###, r###"_373 = &_374;"###, r###"_372 = &_373;"###, r###"_371 = &_372;"###, r###"_370 = &_371;"###, r###"_369 = &_370;"###], r###"_367 = <&&&&&&clap::builder::_infer_ValueParser_for<bool> as clap::builder::impl_prelude::_impls_ValueParserFactory>::value_parser(move _369) -> [return: bb219, unwind unreachable];"###⟩,
    ⟨[], r###"_361 = Arg::value_parser::<ValueParser>(move _362, move _367) -> [return: bb220, unwind unreachable];"###⟩,
    ⟨[r###"_376 = SetTrue;"###], r###"_360 = Arg::action::<ArgAction>(move _361, move _376) -> [return: bb221, unwind unreachable];"###⟩,
    ⟨[], r###"_380 = Arg::help::<&str>(copy _360, const "Print Graphviz DOT to stdout instead of rendering a PDF") -> [return: bb222, unwind unreachable];"###⟩,
    ⟨[r###"_381 = Option::<&str>::None;"###], r###"_379 = Arg::long_help::<Option<&str>>(move _380, move _381) -> [return: bb223, unwind unreachable];"###⟩,
    ⟨[], r###"_378 = Arg::long::<&str>(move _379, const "emit-dot") -> [return: bb224, unwind unreachable];"###⟩,
    ⟨[], r###"_377 = Arg::global(move _378, const true) -> [return: bb225, unwind unreachable];"###⟩,
    ⟨[], r###"_359 = clap::Command::arg::<Arg>(copy _338, copy _377) -> [return: bb226, unwind unreachable];"###⟩,
    ⟨[], r###"_382 = <Command as Subcommand>::augment_subcommands(copy _359) -> [return: bb227, unwind unreachable];"###⟩,
    ⟨[], r###"_384 = clap::Command::version::<&str>(copy _382, const "0.1.2") -> [return: bb228, unwind unreachable];"###⟩,
    ⟨[], r###"_383 = clap::Command::about::<&str>(move _384, const "Check relations between regular-expression languages") -> [return: bb229, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = clap::Command::long_about::<&str>(move _383, const "Check relations between regular-expression languages.\n\nWhen the last argument names an existing readable file (and is not a reserved subcommand name), that file is treated as a benchmark: comment/header lines (leading '#') are stripped, the remaining text is shell-tokenized (supporting single and double quotes), and the resulting tokens become the CLI arguments after any preceding flags. Examples:\n\nregexrel path/to/bench.md\nregexrel --backend derivatives path/to/bench.md\n\nwhere the file contains e.g.\n\n# overlap: a+b vs ab+\noverlap 'a+b' 'ab+'\n\nSubcommand names (empty, match, overlap, includes, equivalent, syntax, draw) are never interpreted as benchmark paths.\n\nDraw an automaton as a Graphviz PDF (requires `dot` on PATH):\n\nregexrel --draw nfa 'a+b'\nregexrel --draw dfa --output dfa.pdf '(a|b)*a'\nregexrel --draw minimized --emit-dot '[ab]+'") -> [return: bb230, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli4541 : Body :=
  ⟨4541, 4545, 4550, r###"const <impl at src/main.rs:21:17: 21:23>::augment_args::promoted[0]: &ArgAction = {"###, 1, [
    ⟨[r###"_1 = SetTrue;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli4552 : Body :=
  ⟨4552, 4556, 4561, r###"const <impl at src/main.rs:21:17: 21:23>::augment_args::promoted[1]: &ArgAction = {"###, 1, [
    ⟨[r###"_1 = Set;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli4563 : Body :=
  ⟨4563, 4567, 4572, r###"const <impl at src/main.rs:21:17: 21:23>::augment_args::promoted[2]: &ArgAction = {"###, 1, [
    ⟨[r###"_1 = Set;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli4574 : Body :=
  ⟨4574, 4578, 4583, r###"const <impl at src/main.rs:21:17: 21:23>::augment_args::promoted[3]: &ArgAction = {"###, 1, [
    ⟨[r###"_1 = Set;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli4585 : Body :=
  ⟨4585, 4589, 4594, r###"const <impl at src/main.rs:21:17: 21:23>::augment_args::promoted[4]: &ArgAction = {"###, 1, [
    ⟨[r###"_1 = Set;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli4596 : Body :=
  ⟨4596, 4600, 4605, r###"const <impl at src/main.rs:21:17: 21:23>::augment_args::promoted[5]: &ArgAction = {"###, 1, [
    ⟨[r###"_1 = SetTrue;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli4607 : Body :=
  ⟨4607, 4611, 4616, r###"const <impl at src/main.rs:21:17: 21:23>::augment_args::promoted[6]: &ArgAction = {"###, 1, [
    ⟨[r###"_1 = SetTrue;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli4618 : Body :=
  ⟨4618, 4622, 4627, r###"const <impl at src/main.rs:21:17: 21:23>::augment_args::promoted[7]: &ArgAction = {"###, 1, [
    ⟨[r###"_1 = SetTrue;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli7029 : Body :=
  ⟨7029, 7033, 7037, r###"fn <impl at src/main.rs:132:10: 132:15>::clone(_1: &OrientationArg) -> OrientationArg {"###, 1, [
    ⟨[r###"_0 = copy (*_1);"###], r###"return;"###⟩]⟩

def cli7091 : Body :=
  ⟨7091, 7094, 7098, r###"fn <impl at src/main.rs:132:30: 132:37>::default() -> OrientationArg {"###, 1, [
    ⟨[r###"_0 = OrientationArg::Forward;"###], r###"return;"###⟩]⟩

def cli7100 : Body :=
  ⟨7100, 7104, 7109, r###"fn <impl at src/main.rs:132:39: 132:48>::value_variants() -> &[OrientationArg] {"###, 1, [
    ⟨[r###"_1 = const <OrientationArg as clap::ValueEnum>::value_variants::<'_>::promoted[0];"###, r###"_0 = copy _1 as &[OrientationArg] (PointerCoercion(Unsize, Implicit));"###], r###"return;"###⟩]⟩

def cli7111 : Body :=
  ⟨7111, 7118, 7126, r###"const <impl at src/main.rs:132:39: 132:48>::value_variants::promoted[0]: &[OrientationArg; 3] = {"###, 1, [
    ⟨[r###"_2 = OrientationArg::Forward;"###, r###"_3 = OrientationArg::Reversed;"###, r###"_4 = OrientationArg::Auto;"###, r###"_1 = [move _2, move _3, move _4];"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli7128 : Body :=
  ⟨7128, 7139, 7190, r###"fn <impl at src/main.rs:132:39: 132:48>::to_possible_value(_1: &OrientationArg) -> Option<PossibleValue> {"###, 1, [
    ⟨[r###"_2 = discriminant((*_1));"###], r###"switchInt(move _2) -> [0: bb3, 1: bb2, 2: bb1, otherwise: bb11];"###⟩,
    ⟨[], r###"_8 = PossibleValue::new::<&str>(const "auto") -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"_6 = PossibleValue::new::<&str>(const "reversed") -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = PossibleValue::new::<&str>(const "forward") -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = PossibleValue::help::<&str>(move _4, const "Analyze the languages exactly as written (default)") -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _3);"###], r###"goto -> bb10;"###⟩,
    ⟨[], r###"_5 = PossibleValue::help::<&str>(move _6, const "Reverse the language(s) before invoking the selected backend") -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _5);"###], r###"goto -> bb10;"###⟩,
    ⟨[], r###"_7 = PossibleValue::help::<&str>(move _8, const "Probe both directions for binary relations, then adaptively continue only when one direction is materially cheaper. Unary queries stay forward") -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _7);"###], r###"goto -> bb10;"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"unreachable;"###⟩]⟩

def cli7264 : Body :=
  ⟨7264, 7268, 7272, r###"fn <impl at src/main.rs:154:10: 154:15>::clone(_1: &BackendArg) -> BackendArg {"###, 1, [
    ⟨[r###"_0 = copy (*_1);"###], r###"return;"###⟩]⟩

def cli7380 : Body :=
  ⟨7380, 7383, 7387, r###"fn <impl at src/main.rs:154:30: 154:37>::default() -> BackendArg {"###, 1, [
    ⟨[r###"_0 = BackendArg::Automata;"###], r###"return;"###⟩]⟩

def cli7389 : Body :=
  ⟨7389, 7393, 7398, r###"fn <impl at src/main.rs:154:39: 154:48>::value_variants() -> &[BackendArg] {"###, 1, [
    ⟨[r###"_1 = const <BackendArg as clap::ValueEnum>::value_variants::<'_>::promoted[0];"###, r###"_0 = copy _1 as &[BackendArg] (PointerCoercion(Unsize, Implicit));"###], r###"return;"###⟩]⟩

def cli7400 : Body :=
  ⟨7400, 7413, 7427, r###"const <impl at src/main.rs:154:39: 154:48>::value_variants::promoted[0]: &[BackendArg; 9] = {"###, 1, [
    ⟨[r###"_2 = BackendArg::Automata;"###, r###"_3 = BackendArg::Reversal;"###, r###"_4 = BackendArg::Minimized;"###, r###"_5 = BackendArg::Derivatives;"###, r###"_6 = BackendArg::Antimirov;"###, r###"_7 = BackendArg::Abstraction;"###, r###"_8 = BackendArg::Antichain;"###, r###"_9 = BackendArg::Hkc;"###, r###"_10 = BackendArg::Portfolio;"###, r###"_1 = [move _2, move _3, move _4, move _5, move _6, move _7, move _8, move _9, move _10];"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli7429 : Body :=
  ⟨7429, 7452, 7581, r###"fn <impl at src/main.rs:154:39: 154:48>::to_possible_value(_1: &BackendArg) -> Option<PossibleValue> {"###, 1, [
    ⟨[r###"_2 = discriminant((*_1));"###], r###"switchInt(move _2) -> [0: bb9, 1: bb8, 2: bb7, 3: bb6, 4: bb5, 5: bb4, 6: bb3, 7: bb2, 8: bb1, otherwise: bb29];"###⟩,
    ⟨[], r###"_20 = PossibleValue::new::<&str>(const "portfolio") -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[], r###"_18 = PossibleValue::new::<&str>(const "hkc") -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[], r###"_16 = PossibleValue::new::<&str>(const "antichain") -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = PossibleValue::new::<&str>(const "abstraction") -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[], r###"_12 = PossibleValue::new::<&str>(const "antimirov") -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[], r###"_10 = PossibleValue::new::<&str>(const "derivatives") -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[], r###"_8 = PossibleValue::new::<&str>(const "minimized") -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"_6 = PossibleValue::new::<&str>(const "reversal") -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = PossibleValue::new::<&str>(const "automata") -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = PossibleValue::help::<&str>(move _4, const "Historical forward-only on-the-fly subset product. The default; well-exercised, no upfront determinization cost") -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _3);"###], r###"goto -> bb28;"###⟩,
    ⟨[], r###"_5 = PossibleValue::help::<&str>(move _6, const "Automata backend with a bounded reverse-language probe for inclusion/equivalence before falling back to the forward BFS") -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _5);"###], r###"goto -> bb28;"###⟩,
    ⟨[], r###"_7 = PossibleValue::help::<&str>(move _8, const "Determinize and minimize each pattern first, then check equivalence via canonical-form isomorphism (no search needed when it holds) or fall back to a product search over the minimized DFAs otherwise") -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _7);"###], r###"goto -> bb28;"###⟩,
    ⟨[], r###"_9 = PossibleValue::help::<&str>(move _10, const "Brzozowski derivatives: residual expressions + product BFS over normalized residual pairs. Independent technique for cross-checking and for patterns whose residual space is small") -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _9);"###], r###"goto -> bb28;"###⟩,
    ⟨[], r###"_11 = PossibleValue::help::<&str>(move _12, const "Antimirov partial derivatives: finite sets of residuals (linear forms) + product BFS over form pairs. Same language theory as Brzozowski, but the set representation maps more directly to NFA states and can stay smaller under alternation") -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _11);"###], r###"goto -> bb28;"###⟩,
    ⟨[], r###"_13 = PossibleValue::help::<&str>(move _14, const "Common-subexpression abstraction + CEGAR for inclusion/equivalence. Shared subexpressions become fresh markers; positive proofs transfer to the original languages, and unresolved cases use the chosen inner backend on the originals. Overlap uses exact minimum-word checking followed by concrete automata search to preserve canonical witnesses") -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _13);"###], r###"goto -> bb28;"###⟩,
    ⟨[], r###"_15 = PossibleValue::help::<&str>(move _16, const "Antichain inclusion (De Wulf et al., CAV'06): individual NFA-A states paired with subsets of B, pruned by subsumption. Independent engine; designed for suffix-tracking / window languages where subset construction is Θ(2ⁿ)") -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _15);"###], r###"goto -> bb28;"###⟩,
    ⟨[], r###"_17 = PossibleValue::help::<&str>(move _18, const "Bisimulation up to congruence (Bonchi & Pous, POPL'13): decides `equivalent` directly over a combined `A ⊔ B` NFA without determinizing either side, pruning states already implied by unions of previously-confirmed pairs. `includes` reduces to equivalence (`A ∪ B == B`); `overlap` delegates to `automata` (HKC brings no advantage there — nothing to determinize away)") -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _17);"###], r###"goto -> bb28;"###⟩,
    ⟨[], r###"_19 = PossibleValue::help::<&str>(move _20, const "Complementary solver portfolio. First tries exact decomposition at a provably unique shared separator, then uses bounded automata followed by HKC under one shared state/time budget. Intended for hard instances where the two engines have complementary failure modes") -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _19);"###], r###"goto -> bb28;"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"unreachable;"###⟩]⟩

def cli7778 : Body :=
  ⟨7778, 7782, 7786, r###"fn <impl at src/main.rs:202:10: 202:15>::clone(_1: &AbstractionInnerArg) -> AbstractionInnerArg {"###, 1, [
    ⟨[r###"_0 = copy (*_1);"###], r###"return;"###⟩]⟩

def cli7867 : Body :=
  ⟨7867, 7870, 7874, r###"fn <impl at src/main.rs:202:30: 202:37>::default() -> AbstractionInnerArg {"###, 1, [
    ⟨[r###"_0 = AbstractionInnerArg::Automata;"###], r###"return;"###⟩]⟩

def cli7876 : Body :=
  ⟨7876, 7880, 7885, r###"fn <impl at src/main.rs:202:39: 202:48>::value_variants() -> &[AbstractionInnerArg] {"###, 1, [
    ⟨[r###"_1 = const <AbstractionInnerArg as clap::ValueEnum>::value_variants::<'_>::promoted[0];"###, r###"_0 = copy _1 as &[AbstractionInnerArg] (PointerCoercion(Unsize, Implicit));"###], r###"return;"###⟩]⟩

def cli7887 : Body :=
  ⟨7887, 7897, 7908, r###"const <impl at src/main.rs:202:39: 202:48>::value_variants::promoted[0]: &[AbstractionInnerArg; 6] = {"###, 1, [
    ⟨[r###"_2 = AbstractionInnerArg::Automata;"###, r###"_3 = AbstractionInnerArg::Minimized;"###, r###"_4 = AbstractionInnerArg::Derivatives;"###, r###"_5 = AbstractionInnerArg::Antimirov;"###, r###"_6 = AbstractionInnerArg::Antichain;"###, r###"_7 = AbstractionInnerArg::Hkc;"###, r###"_1 = [move _2, move _3, move _4, move _5, move _6, move _7];"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli7910 : Body :=
  ⟨7910, 7927, 8017, r###"fn <impl at src/main.rs:202:39: 202:48>::to_possible_value(_1: &AbstractionInnerArg) -> Option<PossibleValue> {"###, 1, [
    ⟨[r###"_2 = discriminant((*_1));"###], r###"switchInt(move _2) -> [0: bb6, 1: bb5, 2: bb4, 3: bb3, 4: bb2, 5: bb1, otherwise: bb20];"###⟩,
    ⟨[], r###"_14 = PossibleValue::new::<&str>(const "hkc") -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[], r###"_12 = PossibleValue::new::<&str>(const "antichain") -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"_10 = PossibleValue::new::<&str>(const "antimirov") -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[], r###"_8 = PossibleValue::new::<&str>(const "derivatives") -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[], r###"_6 = PossibleValue::new::<&str>(const "minimized") -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = PossibleValue::new::<&str>(const "automata") -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = PossibleValue::help::<&str>(move _4, const "On-the-fly product (default; matches historical `abstraction` behaviour)") -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _3);"###], r###"goto -> bb19;"###⟩,
    ⟨[], r###"_5 = PossibleValue::help::<&str>(move _6, const "Determinize + minimize, then product / isomorphism") -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _5);"###], r###"goto -> bb19;"###⟩,
    ⟨[], r###"_7 = PossibleValue::help::<&str>(move _8, const "Brzozowski residual product") -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _7);"###], r###"goto -> bb19;"###⟩,
    ⟨[], r###"_9 = PossibleValue::help::<&str>(move _10, const "Antimirov partial-derivative product") -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _9);"###], r###"goto -> bb19;"###⟩,
    ⟨[], r###"_11 = PossibleValue::help::<&str>(move _12, const "Antichain inclusion / NFA-product engine") -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _11);"###], r###"goto -> bb19;"###⟩,
    ⟨[], r###"_13 = PossibleValue::help::<&str>(move _14, const "Bisimulation up to congruence") -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _13);"###], r###"goto -> bb19;"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"unreachable;"###⟩]⟩

def cli8080 : Body :=
  ⟨8080, 8084, 8088, r###"fn <impl at src/main.rs:219:10: 219:15>::clone(_1: &AlphabetArg) -> AlphabetArg {"###, 1, [
    ⟨[r###"_0 = copy (*_1);"###], r###"return;"###⟩]⟩

def cli8133 : Body :=
  ⟨8133, 8137, 8142, r###"fn <impl at src/main.rs:219:30: 219:39>::value_variants() -> &[AlphabetArg] {"###, 1, [
    ⟨[r###"_1 = const <AlphabetArg as clap::ValueEnum>::value_variants::<'_>::promoted[0];"###, r###"_0 = copy _1 as &[AlphabetArg] (PointerCoercion(Unsize, Implicit));"###], r###"return;"###⟩]⟩

def cli8144 : Body :=
  ⟨8144, 8150, 8157, r###"const <impl at src/main.rs:219:30: 219:39>::value_variants::promoted[0]: &[AlphabetArg; 2] = {"###, 1, [
    ⟨[r###"_2 = AlphabetArg::Ascii;"###, r###"_3 = AlphabetArg::Unicode;"###, r###"_1 = [move _2, move _3];"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli8159 : Body :=
  ⟨8159, 8166, 8196, r###"fn <impl at src/main.rs:219:30: 219:39>::to_possible_value(_1: &AlphabetArg) -> Option<PossibleValue> {"###, 1, [
    ⟨[r###"_2 = discriminant((*_1));"###], r###"switchInt(move _2) -> [0: bb2, 1: bb1, otherwise: bb6];"###⟩,
    ⟨[], r###"_4 = PossibleValue::new::<&str>(const "unicode") -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = PossibleValue::new::<&str>(const "ascii") -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _3);"###], r###"goto -> bb5;"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _4);"###], r###"goto -> bb5;"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"unreachable;"###⟩]⟩

def cli8206 : Body :=
  ⟨8206, 8210, 8214, r###"fn <impl at src/main.rs:225:10: 225:15>::clone(_1: &DrawKindArg) -> DrawKindArg {"###, 1, [
    ⟨[r###"_0 = copy (*_1);"###], r###"return;"###⟩]⟩

def cli8283 : Body :=
  ⟨8283, 8287, 8292, r###"fn <impl at src/main.rs:225:45: 225:54>::value_variants() -> &[DrawKindArg] {"###, 1, [
    ⟨[r###"_1 = const <DrawKindArg as clap::ValueEnum>::value_variants::<'_>::promoted[0];"###, r###"_0 = copy _1 as &[DrawKindArg] (PointerCoercion(Unsize, Implicit));"###], r###"return;"###⟩]⟩

def cli8294 : Body :=
  ⟨8294, 8301, 8309, r###"const <impl at src/main.rs:225:45: 225:54>::value_variants::promoted[0]: &[DrawKindArg; 3] = {"###, 1, [
    ⟨[r###"_2 = DrawKindArg::Nfa;"###, r###"_3 = DrawKindArg::Dfa;"###, r###"_4 = DrawKindArg::Minimized;"###, r###"_1 = [move _2, move _3, move _4];"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli8311 : Body :=
  ⟨8311, 8319, 8358, r###"fn <impl at src/main.rs:225:45: 225:54>::to_possible_value(_1: &DrawKindArg) -> Option<PossibleValue> {"###, 1, [
    ⟨[r###"_2 = discriminant((*_1));"###], r###"switchInt(move _2) -> [0: bb3, 1: bb2, 2: bb1, otherwise: bb8];"###⟩,
    ⟨[], r###"_5 = PossibleValue::new::<&str>(const "minimized") -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = PossibleValue::new::<&str>(const "dfa") -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = PossibleValue::new::<&str>(const "nfa") -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _3);"###], r###"goto -> bb7;"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _4);"###], r###"goto -> bb7;"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _5);"###], r###"goto -> bb7;"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"unreachable;"###⟩]⟩

def cli8435 : Body :=
  ⟨8435, 8439, 8443, r###"fn <impl at src/main.rs:251:10: 251:15>::clone(_1: &FailOn) -> FailOn {"###, 1, [
    ⟨[r###"_0 = copy (*_1);"###], r###"return;"###⟩]⟩

def cli8506 : Body :=
  ⟨8506, 8509, 8513, r###"fn <impl at src/main.rs:251:30: 251:37>::default() -> FailOn {"###, 1, [
    ⟨[r###"_0 = FailOn::Never;"###], r###"return;"###⟩]⟩

def cli8530 : Body :=
  ⟨8530, 8534, 8539, r###"fn <impl at src/main.rs:251:54: 251:63>::value_variants() -> &[FailOn] {"###, 1, [
    ⟨[r###"_1 = const <FailOn as clap::ValueEnum>::value_variants::<'_>::promoted[0];"###, r###"_0 = copy _1 as &[FailOn] (PointerCoercion(Unsize, Implicit));"###], r###"return;"###⟩]⟩

def cli8541 : Body :=
  ⟨8541, 8549, 8558, r###"const <impl at src/main.rs:251:54: 251:63>::value_variants::promoted[0]: &[FailOn; 4] = {"###, 1, [
    ⟨[r###"_2 = FailOn::Never;"###, r###"_3 = FailOn::No;"###, r###"_4 = FailOn::Unknown;"###, r###"_5 = FailOn::NonYes;"###, r###"_1 = [move _2, move _3, move _4, move _5];"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli8560 : Body :=
  ⟨8560, 8569, 8617, r###"fn <impl at src/main.rs:251:54: 251:63>::to_possible_value(_1: &FailOn) -> Option<PossibleValue> {"###, 1, [
    ⟨[r###"_2 = discriminant((*_1));"###], r###"switchInt(move _2) -> [0: bb4, 1: bb3, 2: bb2, 3: bb1, otherwise: bb10];"###⟩,
    ⟨[], r###"_6 = PossibleValue::new::<&str>(const "non-yes") -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = PossibleValue::new::<&str>(const "unknown") -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = PossibleValue::new::<&str>(const "no") -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = PossibleValue::new::<&str>(const "never") -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _3);"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _4);"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _5);"###], r###"goto -> bb9;"###⟩,
    ⟨[r###"_0 = Option::<PossibleValue>::Some(move _6);"###], r###"goto -> bb9;"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"unreachable;"###⟩]⟩

def cli8846 : Body :=
  ⟨8846, 8852, 8868, r###"fn <impl at src/main.rs:260:17: 260:27>::from_arg_matches(_1: &ArgMatches) -> Result<Command, clap::error::Error> {"###, 1, [
    ⟨[], r###"_3 = <ArgMatches as Clone>::clone(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_2 = &mut _3;"###], r###"_0 = <Command as FromArgMatches>::from_arg_matches_mut(copy _2) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli8870 : Body :=
  ⟨8870, 9146, 9685, r###"fn <impl at src/main.rs:260:17: 260:27>::from_arg_matches_mut(_1: &mut ArgMatches) -> Result<Command, clap::error::Error> {"###, 1, [
    ⟨[], r###"_2 = ArgMatches::remove_subcommand(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_3 = discriminant(_2);"###], r###"switchInt(move _3) -> [1: bb2, 0: bb103, otherwise: bb10];"###⟩,
    ⟨[r###"_4 = move (((_2 as Some).0: (std::string::String, clap::ArgMatches)).0: std::string::String);"###, r###"_5 = move (((_2 as Some).0: (std::string::String, clap::ArgMatches)).1: clap::ArgMatches);"###, r###"_6 = &mut _5;"###, r###"_8 = &_4;"###, r###"_9 = const <Command as clap::FromArgMatches>::from_arg_matches_mut::promoted[6];"###], r###"_7 = <std::string::String as PartialEq<&str>>::eq(move _8, move _9) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _7) -> [0: bb13, otherwise: bb4];"###⟩,
    ⟨[r###"_11 = &(*_6);"###, r###"_12 = const "";"###], r###"_10 = ArgMatches::contains_id(move _11, move _12) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _10) -> [0: bb6, otherwise: bb13];"###⟩,
    ⟨[r###"_17 = const "regex";"###], r###"_16 = ArgMatches::remove_one::<std::string::String>(copy _6, move _17) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_15 = Option::<std::string::String>::ok_or_else::<clap::error::Error, {closure@src/main.rs:263:20: 263:26}>(move _16, const ZeroSized: {closure@src/main.rs:263:20: 263:26}) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = <Result<std::string::String, clap::error::Error> as Try>::branch(move _15) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[r###"_18 = discriminant(_14);"###], r###"switchInt(move _18) -> [0: bb11, 1: bb12, otherwise: bb10];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_20 = move ((_14 as Continue).0: std::string::String);"###, r###"_13 = Command::Empty { regex: copy _20 };"###, r###"_0 = Result::<Command, clap::error::Error>::Ok(move _13);"###], r###"goto -> bb106;"###⟩,
    ⟨[r###"_19 = move ((_14 as Break).0: std::result::Result<!, clap::error::Error>);"###], r###"_0 = <Result<Command, clap::error::Error> as FromResidual<Result<!, clap::error::Error>>>::from_residual(copy _19) -> [return: bb106, unwind unreachable];"###⟩,
    ⟨[r###"_22 = &_4;"###, r###"_23 = const <Command as clap::FromArgMatches>::from_arg_matches_mut::promoted[5];"###], r###"_21 = <std::string::String as PartialEq<&str>>::eq(move _22, move _23) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _21) -> [0: bb29, otherwise: bb15];"###⟩,
    ⟨[r###"_25 = &(*_6);"###, r###"_26 = const "";"###], r###"_24 = ArgMatches::contains_id(move _25, move _26) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _24) -> [0: bb17, otherwise: bb29];"###⟩,
    ⟨[r###"_32 = const "regex";"###], r###"_31 = ArgMatches::remove_one::<std::string::String>(copy _6, move _32) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[], r###"_30 = Option::<std::string::String>::ok_or_else::<clap::error::Error, {closure@src/main.rs:265:20: 265:26}>(move _31, const ZeroSized: {closure@src/main.rs:265:20: 265:26}) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[], r###"_29 = <Result<std::string::String, clap::error::Error> as Try>::branch(move _30) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_33 = discriminant(_29);"###], r###"switchInt(move _33) -> [0: bb21, 1: bb22, otherwise: bb10];"###⟩,
    ⟨[r###"_35 = move ((_29 as Continue).0: std::string::String);"###, r###"_28 = move _35;"###, r###"_39 = const "input";"###], r###"_38 = ArgMatches::remove_one::<std::string::String>(copy _6, move _39) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_34 = move ((_29 as Break).0: std::result::Result<!, clap::error::Error>);"###], r###"_0 = <Result<Command, clap::error::Error> as FromResidual<Result<!, clap::error::Error>>>::from_residual(copy _34) -> [return: bb106, unwind unreachable];"###⟩,
    ⟨[], r###"_37 = Option::<std::string::String>::ok_or_else::<clap::error::Error, {closure@src/main.rs:265:35: 265:41}>(move _38, const ZeroSized: {closure@src/main.rs:265:35: 265:41}) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[], r###"_36 = <Result<std::string::String, clap::error::Error> as Try>::branch(move _37) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_40 = discriminant(_36);"###], r###"switchInt(move _40) -> [0: bb26, 1: bb27, otherwise: bb10];"###⟩,
    ⟨[r###"_42 = move ((_36 as Continue).0: std::string::String);"###, r###"_27 = Command::Match { regex: move _28, input: copy _42 };"###, r###"_0 = Result::<Command, clap::error::Error>::Ok(move _27);"###], r###"goto -> bb106;"###⟩,
    ⟨[r###"_41 = move ((_36 as Break).0: std::result::Result<!, clap::error::Error>);"###], r###"_0 = <Result<Command, clap::error::Error> as FromResidual<Result<!, clap::error::Error>>>::from_residual(copy _41) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_28) -> [return: bb106, unwind unreachable];"###⟩,
    ⟨[r###"_44 = &_4;"###, r###"_45 = const <Command as clap::FromArgMatches>::from_arg_matches_mut::promoted[4];"###], r###"_43 = <std::string::String as PartialEq<&str>>::eq(move _44, move _45) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _43) -> [0: bb45, otherwise: bb31];"###⟩,
    ⟨[r###"_47 = &(*_6);"###, r###"_48 = const "";"###], r###"_46 = ArgMatches::contains_id(move _47, move _48) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _46) -> [0: bb33, otherwise: bb45];"###⟩,
    ⟨[r###"_54 = const "left";"###], r###"_53 = ArgMatches::remove_one::<std::string::String>(copy _6, move _54) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨[], r###"_52 = Option::<std::string::String>::ok_or_else::<clap::error::Error, {closure@src/main.rs:267:21: 267:27}>(move _53, const ZeroSized: {closure@src/main.rs:267:21: 267:27}) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨[], r###"_51 = <Result<std::string::String, clap::error::Error> as Try>::branch(move _52) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[r###"_55 = discriminant(_51);"###], r###"switchInt(move _55) -> [0: bb37, 1: bb38, otherwise: bb10];"###⟩,
    ⟨[r###"_57 = move ((_51 as Continue).0: std::string::String);"###, r###"_50 = move _57;"###, r###"_61 = const "right";"###], r###"_60 = ArgMatches::remove_one::<std::string::String>(copy _6, move _61) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨[r###"_56 = move ((_51 as Break).0: std::result::Result<!, clap::error::Error>);"###], r###"_0 = <Result<Command, clap::error::Error> as FromResidual<Result<!, clap::error::Error>>>::from_residual(copy _56) -> [return: bb106, unwind unreachable];"###⟩,
    ⟨[], r###"_59 = Option::<std::string::String>::ok_or_else::<clap::error::Error, {closure@src/main.rs:267:36: 267:42}>(move _60, const ZeroSized: {closure@src/main.rs:267:36: 267:42}) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[], r###"_58 = <Result<std::string::String, clap::error::Error> as Try>::branch(move _59) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[r###"_62 = discriminant(_58);"###], r###"switchInt(move _62) -> [0: bb42, 1: bb43, otherwise: bb10];"###⟩,
    ⟨[r###"_64 = move ((_58 as Continue).0: std::string::String);"###, r###"_49 = Command::Overlap { left: move _50, right: copy _64 };"###, r###"_0 = Result::<Command, clap::error::Error>::Ok(move _49);"###], r###"goto -> bb106;"###⟩,
    ⟨[r###"_63 = move ((_58 as Break).0: std::result::Result<!, clap::error::Error>);"###], r###"_0 = <Result<Command, clap::error::Error> as FromResidual<Result<!, clap::error::Error>>>::from_residual(copy _63) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_50) -> [return: bb106, unwind unreachable];"###⟩,
    ⟨[r###"_66 = &_4;"###, r###"_67 = const <Command as clap::FromArgMatches>::from_arg_matches_mut::promoted[3];"###], r###"_65 = <std::string::String as PartialEq<&str>>::eq(move _66, move _67) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _65) -> [0: bb61, otherwise: bb47];"###⟩,
    ⟨[r###"_69 = &(*_6);"###, r###"_70 = const "";"###], r###"_68 = ArgMatches::contains_id(move _69, move _70) -> [return: bb48, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _68) -> [0: bb49, otherwise: bb61];"###⟩,
    ⟨[r###"_76 = const "left";"###], r###"_75 = ArgMatches::remove_one::<std::string::String>(copy _6, move _76) -> [return: bb50, unwind unreachable];"###⟩,
    ⟨[], r###"_74 = Option::<std::string::String>::ok_or_else::<clap::error::Error, {closure@src/main.rs:269:22: 269:28}>(move _75, const ZeroSized: {closure@src/main.rs:269:22: 269:28}) -> [return: bb51, unwind unreachable];"###⟩,
    ⟨[], r###"_73 = <Result<std::string::String, clap::error::Error> as Try>::branch(move _74) -> [return: bb52, unwind unreachable];"###⟩,
    ⟨[r###"_77 = discriminant(_73);"###], r###"switchInt(move _77) -> [0: bb53, 1: bb54, otherwise: bb10];"###⟩,
    ⟨[r###"_79 = move ((_73 as Continue).0: std::string::String);"###, r###"_72 = move _79;"###, r###"_83 = const "right";"###], r###"_82 = ArgMatches::remove_one::<std::string::String>(copy _6, move _83) -> [return: bb55, unwind unreachable];"###⟩,
    ⟨[r###"_78 = move ((_73 as Break).0: std::result::Result<!, clap::error::Error>);"###], r###"_0 = <Result<Command, clap::error::Error> as FromResidual<Result<!, clap::error::Error>>>::from_residual(copy _78) -> [return: bb106, unwind unreachable];"###⟩,
    ⟨[], r###"_81 = Option::<std::string::String>::ok_or_else::<clap::error::Error, {closure@src/main.rs:269:37: 269:43}>(move _82, const ZeroSized: {closure@src/main.rs:269:37: 269:43}) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨[], r###"_80 = <Result<std::string::String, clap::error::Error> as Try>::branch(move _81) -> [return: bb57, unwind unreachable];"###⟩,
    ⟨[r###"_84 = discriminant(_80);"###], r###"switchInt(move _84) -> [0: bb58, 1: bb59, otherwise: bb10];"###⟩,
    ⟨[r###"_86 = move ((_80 as Continue).0: std::string::String);"###, r###"_71 = Command::Includes { left: move _72, right: copy _86 };"###, r###"_0 = Result::<Command, clap::error::Error>::Ok(move _71);"###], r###"goto -> bb106;"###⟩,
    ⟨[r###"_85 = move ((_80 as Break).0: std::result::Result<!, clap::error::Error>);"###], r###"_0 = <Result<Command, clap::error::Error> as FromResidual<Result<!, clap::error::Error>>>::from_residual(copy _85) -> [return: bb60, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_72) -> [return: bb106, unwind unreachable];"###⟩,
    ⟨[r###"_88 = &_4;"###, r###"_89 = const <Command as clap::FromArgMatches>::from_arg_matches_mut::promoted[2];"###], r###"_87 = <std::string::String as PartialEq<&str>>::eq(move _88, move _89) -> [return: bb62, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _87) -> [0: bb77, otherwise: bb63];"###⟩,
    ⟨[r###"_91 = &(*_6);"###, r###"_92 = const "";"###], r###"_90 = ArgMatches::contains_id(move _91, move _92) -> [return: bb64, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _90) -> [0: bb65, otherwise: bb77];"###⟩,
    ⟨[r###"_98 = const "left";"###], r###"_97 = ArgMatches::remove_one::<std::string::String>(copy _6, move _98) -> [return: bb66, unwind unreachable];"###⟩,
    ⟨[], r###"_96 = Option::<std::string::String>::ok_or_else::<clap::error::Error, {closure@src/main.rs:271:24: 271:30}>(move _97, const ZeroSized: {closure@src/main.rs:271:24: 271:30}) -> [return: bb67, unwind unreachable];"###⟩,
    ⟨[], r###"_95 = <Result<std::string::String, clap::error::Error> as Try>::branch(move _96) -> [return: bb68, unwind unreachable];"###⟩,
    ⟨[r###"_99 = discriminant(_95);"###], r###"switchInt(move _99) -> [0: bb69, 1: bb70, otherwise: bb10];"###⟩,
    ⟨[r###"_101 = move ((_95 as Continue).0: std::string::String);"###, r###"_94 = move _101;"###, r###"_105 = const "right";"###], r###"_104 = ArgMatches::remove_one::<std::string::String>(copy _6, move _105) -> [return: bb71, unwind unreachable];"###⟩,
    ⟨[r###"_100 = move ((_95 as Break).0: std::result::Result<!, clap::error::Error>);"###], r###"_0 = <Result<Command, clap::error::Error> as FromResidual<Result<!, clap::error::Error>>>::from_residual(copy _100) -> [return: bb106, unwind unreachable];"###⟩,
    ⟨[], r###"_103 = Option::<std::string::String>::ok_or_else::<clap::error::Error, {closure@src/main.rs:271:39: 271:45}>(move _104, const ZeroSized: {closure@src/main.rs:271:39: 271:45}) -> [return: bb72, unwind unreachable];"###⟩,
    ⟨[], r###"_102 = <Result<std::string::String, clap::error::Error> as Try>::branch(move _103) -> [return: bb73, unwind unreachable];"###⟩,
    ⟨[r###"_106 = discriminant(_102);"###], r###"switchInt(move _106) -> [0: bb74, 1: bb75, otherwise: bb10];"###⟩,
    ⟨[r###"_108 = move ((_102 as Continue).0: std::string::String);"###, r###"_93 = Command::Equivalent { left: move _94, right: copy _108 };"###, r###"_0 = Result::<Command, clap::error::Error>::Ok(move _93);"###], r###"goto -> bb106;"###⟩,
    ⟨[r###"_107 = move ((_102 as Break).0: std::result::Result<!, clap::error::Error>);"###], r###"_0 = <Result<Command, clap::error::Error> as FromResidual<Result<!, clap::error::Error>>>::from_residual(copy _107) -> [return: bb76, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_94) -> [return: bb106, unwind unreachable];"###⟩,
    ⟨[r###"_110 = &_4;"###, r###"_111 = const <Command as clap::FromArgMatches>::from_arg_matches_mut::promoted[1];"###], r###"_109 = <std::string::String as PartialEq<&str>>::eq(move _110, move _111) -> [return: bb78, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _109) -> [0: bb82, otherwise: bb79];"###⟩,
    ⟨[r###"_113 = &(*_6);"###, r###"_114 = const "";"###], r###"_112 = ArgMatches::contains_id(move _113, move _114) -> [return: bb80, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _112) -> [0: bb81, otherwise: bb82];"###⟩,
    ⟨[r###"_115 = Command::Syntax;"###, r###"_0 = Result::<Command, clap::error::Error>::Ok(move _115);"###], r###"goto -> bb106;"###⟩,
    ⟨[r###"_117 = &_4;"###, r###"_118 = const <Command as clap::FromArgMatches>::from_arg_matches_mut::promoted[0];"###], r###"_116 = <std::string::String as PartialEq<&str>>::eq(move _117, move _118) -> [return: bb83, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _116) -> [0: bb97, otherwise: bb84];"###⟩,
    ⟨[r###"_120 = &(*_6);"###, r###"_121 = const "";"###], r###"_119 = ArgMatches::contains_id(move _120, move _121) -> [return: bb85, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _119) -> [0: bb86, otherwise: bb97];"###⟩,
    ⟨[r###"_126 = const "kind";"###], r###"_125 = ArgMatches::remove_one::<DrawKindArg>(copy _6, move _126) -> [return: bb87, unwind unreachable];"###⟩,
    ⟨[], r###"_124 = Option::<DrawKindArg>::ok_or_else::<clap::error::Error, {closure@src/main.rs:277:15: 277:26}>(move _125, const ZeroSized: {closure@src/main.rs:277:15: 277:26}) -> [return: bb88, unwind unreachable];"###⟩,
    ⟨[], r###"_123 = <Result<DrawKindArg, clap::error::Error> as Try>::branch(move _124) -> [return: bb89, unwind unreachable];"###⟩,
    ⟨[r###"_127 = discriminant(_123);"###], r###"switchInt(move _127) -> [0: bb90, 1: bb91, otherwise: bb10];"###⟩,
    ⟨[r###"_129 = copy ((_123 as Continue).0: DrawKindArg);"###, r###"_133 = const "regex";"###], r###"_132 = ArgMatches::remove_one::<std::string::String>(copy _6, move _133) -> [return: bb92, unwind unreachable];"###⟩,
    ⟨[r###"_128 = move ((_123 as Break).0: std::result::Result<!, clap::error::Error>);"###], r###"_0 = <Result<Command, clap::error::Error> as FromResidual<Result<!, clap::error::Error>>>::from_residual(copy _128) -> [return: bb106, unwind unreachable];"###⟩,
    ⟨[], r###"_131 = Option::<std::string::String>::ok_or_else::<clap::error::Error, {closure@src/main.rs:279:16: 279:22}>(move _132, const ZeroSized: {closure@src/main.rs:279:16: 279:22}) -> [return: bb93, unwind unreachable];"###⟩,
    ⟨[], r###"_130 = <Result<std::string::String, clap::error::Error> as Try>::branch(move _131) -> [return: bb94, unwind unreachable];"###⟩,
    ⟨[r###"_134 = discriminant(_130);"###], r###"switchInt(move _134) -> [0: bb95, 1: bb96, otherwise: bb10];"###⟩,
    ⟨[r###"_136 = move ((_130 as Continue).0: std::string::String);"###, r###"_122 = Command::Draw { kind: copy _129, regex: copy _136 };"###, r###"_0 = Result::<Command, clap::error::Error>::Ok(move _122);"###], r###"goto -> bb106;"###⟩,
    ⟨[r###"_135 = move ((_130 as Break).0: std::result::Result<!, clap::error::Error>);"###], r###"_0 = <Result<Command, clap::error::Error> as FromResidual<Result<!, clap::error::Error>>>::from_residual(copy _135) -> [return: bb106, unwind unreachable];"###⟩,
    ⟨[r###"_138 = clap::error::ErrorKind::InvalidSubcommand;"###, r###"_143 = &_4;"###, r###"_142 = (move _143,);"###, r###"_150 = no_retag copy (_142.0: &std::string::String);"###], r###"_145 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _150) -> [return: bb98, unwind unreachable];"###⟩,
    ⟨[r###"_144 = [move _145];"###, r###"_146 = const b"\x10the subcommand \'\xc0\x13\' wasn\'t recognized\x00";"###, r###"_147 = &_144;"###], r###"_141 = Arguments::<'_>::new::<39, 1>(move _146, copy _147) -> [return: bb99, unwind unreachable];"###⟩,
    ⟨[], r###"_140 = format(move _141) -> [return: bb100, unwind unreachable];"###⟩,
    ⟨[], r###"_139 = must_use::<std::string::String>(move _140) -> [return: bb101, unwind unreachable];"###⟩,
    ⟨[], r###"_137 = clap::error::Error::raw::<std::string::String>(move _138, move _139) -> [return: bb102, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Command, clap::error::Error>::Err(move _137);"###], r###"drop(_5) -> [return: bb104, unwind unreachable];"###⟩,
    ⟨[r###"_149 = MissingSubcommand;"###], r###"_148 = clap::error::Error::raw::<&str>(move _149, const "a subcommand is required but one was not provided") -> [return: bb105, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_4) -> [return: bb108, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Command, clap::error::Error>::Err(move _148);"###], r###"goto -> bb108;"###⟩,
    ⟨[], r###"drop(_5) -> [return: bb107, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_4) -> [return: bb108, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli9722 : Body :=
  ⟨9722, 9726, 9731, r###"const <impl at src/main.rs:260:17: 260:27>::from_arg_matches_mut::promoted[0]: &&str = {"###, 1, [
    ⟨[r###"_1 = const "draw";"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli9737 : Body :=
  ⟨9737, 9741, 9746, r###"const <impl at src/main.rs:260:17: 260:27>::from_arg_matches_mut::promoted[1]: &&str = {"###, 1, [
    ⟨[r###"_1 = const "syntax";"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli9752 : Body :=
  ⟨9752, 9756, 9761, r###"const <impl at src/main.rs:260:17: 260:27>::from_arg_matches_mut::promoted[2]: &&str = {"###, 1, [
    ⟨[r###"_1 = const "equivalent";"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli9767 : Body :=
  ⟨9767, 9771, 9776, r###"const <impl at src/main.rs:260:17: 260:27>::from_arg_matches_mut::promoted[3]: &&str = {"###, 1, [
    ⟨[r###"_1 = const "includes";"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli9782 : Body :=
  ⟨9782, 9786, 9791, r###"const <impl at src/main.rs:260:17: 260:27>::from_arg_matches_mut::promoted[4]: &&str = {"###, 1, [
    ⟨[r###"_1 = const "overlap";"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli9797 : Body :=
  ⟨9797, 9801, 9806, r###"const <impl at src/main.rs:260:17: 260:27>::from_arg_matches_mut::promoted[5]: &&str = {"###, 1, [
    ⟨[r###"_1 = const "match";"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli9812 : Body :=
  ⟨9812, 9816, 9821, r###"const <impl at src/main.rs:260:17: 260:27>::from_arg_matches_mut::promoted[6]: &&str = {"###, 1, [
    ⟨[r###"_1 = const "empty";"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli9827 : Body :=
  ⟨9827, 9831, 9839, r###"fn <impl at src/main.rs:260:17: 260:27>::from_arg_matches_mut::{closure#0}(_1: {closure@src/main.rs:263:20: 263:26}) -> clap::error::Error {"###, 1, [
    ⟨[r###"_2 = MissingRequiredArgument;"###], r###"_0 = clap::error::Error::raw::<&str>(move _2, const "the following required argument was not provided: regex") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli9848 : Body :=
  ⟨9848, 9852, 9860, r###"fn <impl at src/main.rs:260:17: 260:27>::from_arg_matches_mut::{closure#1}(_1: {closure@src/main.rs:265:20: 265:26}) -> clap::error::Error {"###, 1, [
    ⟨[r###"_2 = MissingRequiredArgument;"###], r###"_0 = clap::error::Error::raw::<&str>(move _2, const "the following required argument was not provided: regex") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli9869 : Body :=
  ⟨9869, 9873, 9881, r###"fn <impl at src/main.rs:260:17: 260:27>::from_arg_matches_mut::{closure#2}(_1: {closure@src/main.rs:265:35: 265:41}) -> clap::error::Error {"###, 1, [
    ⟨[r###"_2 = MissingRequiredArgument;"###], r###"_0 = clap::error::Error::raw::<&str>(move _2, const "the following required argument was not provided: input") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli9890 : Body :=
  ⟨9890, 9894, 9902, r###"fn <impl at src/main.rs:260:17: 260:27>::from_arg_matches_mut::{closure#3}(_1: {closure@src/main.rs:267:21: 267:27}) -> clap::error::Error {"###, 1, [
    ⟨[r###"_2 = MissingRequiredArgument;"###], r###"_0 = clap::error::Error::raw::<&str>(move _2, const "the following required argument was not provided: left") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli9911 : Body :=
  ⟨9911, 9915, 9923, r###"fn <impl at src/main.rs:260:17: 260:27>::from_arg_matches_mut::{closure#4}(_1: {closure@src/main.rs:267:36: 267:42}) -> clap::error::Error {"###, 1, [
    ⟨[r###"_2 = MissingRequiredArgument;"###], r###"_0 = clap::error::Error::raw::<&str>(move _2, const "the following required argument was not provided: right") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli9932 : Body :=
  ⟨9932, 9936, 9944, r###"fn <impl at src/main.rs:260:17: 260:27>::from_arg_matches_mut::{closure#5}(_1: {closure@src/main.rs:269:22: 269:28}) -> clap::error::Error {"###, 1, [
    ⟨[r###"_2 = MissingRequiredArgument;"###], r###"_0 = clap::error::Error::raw::<&str>(move _2, const "the following required argument was not provided: left") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli9953 : Body :=
  ⟨9953, 9957, 9965, r###"fn <impl at src/main.rs:260:17: 260:27>::from_arg_matches_mut::{closure#6}(_1: {closure@src/main.rs:269:37: 269:43}) -> clap::error::Error {"###, 1, [
    ⟨[r###"_2 = MissingRequiredArgument;"###], r###"_0 = clap::error::Error::raw::<&str>(move _2, const "the following required argument was not provided: right") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli9974 : Body :=
  ⟨9974, 9978, 9986, r###"fn <impl at src/main.rs:260:17: 260:27>::from_arg_matches_mut::{closure#7}(_1: {closure@src/main.rs:271:24: 271:30}) -> clap::error::Error {"###, 1, [
    ⟨[r###"_2 = MissingRequiredArgument;"###], r###"_0 = clap::error::Error::raw::<&str>(move _2, const "the following required argument was not provided: left") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli9995 : Body :=
  ⟨9995, 9999, 10007, r###"fn <impl at src/main.rs:260:17: 260:27>::from_arg_matches_mut::{closure#8}(_1: {closure@src/main.rs:271:39: 271:45}) -> clap::error::Error {"###, 1, [
    ⟨[r###"_2 = MissingRequiredArgument;"###], r###"_0 = clap::error::Error::raw::<&str>(move _2, const "the following required argument was not provided: right") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli10016 : Body :=
  ⟨10016, 10020, 10028, r###"fn <impl at src/main.rs:260:17: 260:27>::from_arg_matches_mut::{closure#9}(_1: {closure@src/main.rs:277:15: 277:26}) -> clap::error::Error {"###, 1, [
    ⟨[r###"_2 = MissingRequiredArgument;"###], r###"_0 = clap::error::Error::raw::<&str>(move _2, const "the following required argument was not provided: kind") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli10037 : Body :=
  ⟨10037, 10041, 10049, r###"fn <impl at src/main.rs:260:17: 260:27>::from_arg_matches_mut::{closure#10}(_1: {closure@src/main.rs:279:16: 279:22}) -> clap::error::Error {"###, 1, [
    ⟨[r###"_2 = MissingRequiredArgument;"###], r###"_0 = clap::error::Error::raw::<&str>(move _2, const "the following required argument was not provided: regex") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli11606 : Body :=
  ⟨11606, 12162, 12942, r###"fn <impl at src/main.rs:260:17: 260:27>::augment_subcommands(_1: clap::Command) -> clap::Command {"###, 1, [
    ⟨[], r###"_4 = clap::Command::new::<&str>(const "empty") -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_8 = ArgGroup::new::<&str>(const "Empty") -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_7 = ArgGroup::multiple(move _8, const true) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_10 = <Id as From<&str>>::from(const "regex") -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_9 = [move _10];"###], r###"_6 = ArgGroup::args::<Id, [Id; 1]>(move _7, copy _9) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = clap::Command::group::<ArgGroup>(copy _4, move _6) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_16 = Arg::new::<&str>(const "regex") -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_15 = Arg::value_name::<&str>(move _16, const "REGEX") -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_18 = const <Command as clap::Subcommand>::augment_subcommands::promoted[10];"###], r###"_17 = ArgAction::takes_values(move _18) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = Arg::required(move _15, move _17) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[], r###"_20 = clap::builder::_infer_ValueParser_for::<std::string::String>::new() -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_27 = &_20;"###, r###"_26 = &_27;"###, r###"_25 = &_26;"###, r###"_24 = &_25;"###, r###"_23 = &_24;"###, r###"_22 = &_23;"###, r###"_21 = &_22;"###], r###"_19 = <&&&&&&clap::builder::_infer_ValueParser_for<std::string::String> as clap::builder::impl_prelude::_impls_ValueParserFactory>::value_parser(move _21) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"_13 = Arg::value_parser::<ValueParser>(move _14, move _19) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_28 = Set;"###], r###"_12 = Arg::action::<ArgAction>(move _13, move _28) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = clap::Command::arg::<Arg>(copy _5, copy _12) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"_29 = clap::Command::about::<&str>(copy _11, const "Decide whether a regex language is empty") -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_30 = Option::<&str>::None;"###], r###"_3 = clap::Command::long_about::<Option<&str>>(move _29, move _30) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[], r###"_2 = clap::Command::subcommand::<clap::Command>(copy _1, move _3) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[], r###"_33 = clap::Command::new::<&str>(const "match") -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[], r###"_37 = ArgGroup::new::<&str>(const "Match") -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[], r###"_36 = ArgGroup::multiple(move _37, const true) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[], r###"_39 = <Id as From<&str>>::from(const "regex") -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[], r###"_40 = <Id as From<&str>>::from(const "input") -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_38 = [move _39, move _40];"###], r###"_35 = ArgGroup::args::<Id, [Id; 2]>(move _36, copy _38) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[], r###"_34 = clap::Command::group::<ArgGroup>(copy _33, move _35) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"_46 = Arg::new::<&str>(const "regex") -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[], r###"_45 = Arg::value_name::<&str>(move _46, const "REGEX") -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[r###"_48 = const <Command as clap::Subcommand>::augment_subcommands::promoted[9];"###], r###"_47 = ArgAction::takes_values(move _48) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[], r###"_44 = Arg::required(move _45, move _47) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[], r###"_50 = clap::builder::_infer_ValueParser_for::<std::string::String>::new() -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[r###"_57 = &_50;"###, r###"_56 = &_57;"###, r###"_55 = &_56;"###, r###"_54 = &_55;"###, r###"_53 = &_54;"###, r###"_52 = &_53;"###, r###"_51 = &_52;"###], r###"_49 = <&&&&&&clap::builder::_infer_ValueParser_for<std::string::String> as clap::builder::impl_prelude::_impls_ValueParserFactory>::value_parser(move _51) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"_43 = Arg::value_parser::<ValueParser>(move _44, move _49) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[r###"_58 = Set;"###], r###"_42 = Arg::action::<ArgAction>(move _43, move _58) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[], r###"_41 = clap::Command::arg::<Arg>(copy _34, copy _42) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨[], r###"_64 = Arg::new::<&str>(const "input") -> [return: bb35, unwind unreachable];"###⟩,
    ⟨[], r###"_63 = Arg::value_name::<&str>(move _64, const "INPUT") -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[r###"_66 = const <Command as clap::Subcommand>::augment_subcommands::promoted[8];"###], r###"_65 = ArgAction::takes_values(move _66) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[], r###"_62 = Arg::required(move _63, move _65) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨[], r###"_68 = clap::builder::_infer_ValueParser_for::<std::string::String>::new() -> [return: bb39, unwind unreachable];"###⟩,
    ⟨[r###"_75 = &_68;"###, r###"_74 = &_75;"###, r###"_73 = &_74;"###, r###"_72 = &_73;"###, r###"_71 = &_72;"###, r###"_70 = &_71;"###, r###"_69 = &_70;"###], r###"_67 = <&&&&&&clap::builder::_infer_ValueParser_for<std::string::String> as clap::builder::impl_prelude::_impls_ValueParserFactory>::value_parser(move _69) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[], r###"_61 = Arg::value_parser::<ValueParser>(move _62, move _67) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[r###"_76 = Set;"###], r###"_60 = Arg::action::<ArgAction>(move _61, move _76) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨[], r###"_59 = clap::Command::arg::<Arg>(copy _41, copy _60) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[], r###"_77 = clap::Command::about::<&str>(copy _59, const "Decide whether a concrete string belongs to a regex language") -> [return: bb44, unwind unreachable];"###⟩,
    ⟨[r###"_78 = Option::<&str>::None;"###], r###"_32 = clap::Command::long_about::<Option<&str>>(move _77, move _78) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[], r###"_31 = clap::Command::subcommand::<clap::Command>(copy _2, move _32) -> [return: bb46, unwind unreachable];"###⟩,
    ⟨[], r###"_81 = clap::Command::new::<&str>(const "overlap") -> [return: bb47, unwind unreachable];"###⟩,
    ⟨[], r###"_85 = ArgGroup::new::<&str>(const "Overlap") -> [return: bb48, unwind unreachable];"###⟩,
    ⟨[], r###"_84 = ArgGroup::multiple(move _85, const true) -> [return: bb49, unwind unreachable];"###⟩,
    ⟨[], r###"_87 = <Id as From<&str>>::from(const "left") -> [return: bb50, unwind unreachable];"###⟩,
    ⟨[], r###"_88 = <Id as From<&str>>::from(const "right") -> [return: bb51, unwind unreachable];"###⟩,
    ⟨[r###"_86 = [move _87, move _88];"###], r###"_83 = ArgGroup::args::<Id, [Id; 2]>(move _84, copy _86) -> [return: bb52, unwind unreachable];"###⟩,
    ⟨[], r###"_82 = clap::Command::group::<ArgGroup>(copy _81, move _83) -> [return: bb53, unwind unreachable];"###⟩,
    ⟨[], r###"_94 = Arg::new::<&str>(const "left") -> [return: bb54, unwind unreachable];"###⟩,
    ⟨[], r###"_93 = Arg::value_name::<&str>(move _94, const "LEFT") -> [return: bb55, unwind unreachable];"###⟩,
    ⟨[r###"_96 = const <Command as clap::Subcommand>::augment_subcommands::promoted[7];"###], r###"_95 = ArgAction::takes_values(move _96) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨[], r###"_92 = Arg::required(move _93, move _95) -> [return: bb57, unwind unreachable];"###⟩,
    ⟨[], r###"_98 = clap::builder::_infer_ValueParser_for::<std::string::String>::new() -> [return: bb58, unwind unreachable];"###⟩,
    ⟨[r###"_105 = &_98;"###, r###"_104 = &_105;"###, r###"_103 = &_104;"###, r###"_102 = &_103;"###, r###"_101 = &_102;"###, r###"_100 = &_101;"###, r###"_99 = &_100;"###], r###"_97 = <&&&&&&clap::builder::_infer_ValueParser_for<std::string::String> as clap::builder::impl_prelude::_impls_ValueParserFactory>::value_parser(move _99) -> [return: bb59, unwind unreachable];"###⟩,
    ⟨[], r###"_91 = Arg::value_parser::<ValueParser>(move _92, move _97) -> [return: bb60, unwind unreachable];"###⟩,
    ⟨[r###"_106 = Set;"###], r###"_90 = Arg::action::<ArgAction>(move _91, move _106) -> [return: bb61, unwind unreachable];"###⟩,
    ⟨[], r###"_89 = clap::Command::arg::<Arg>(copy _82, copy _90) -> [return: bb62, unwind unreachable];"###⟩,
    ⟨[], r###"_112 = Arg::new::<&str>(const "right") -> [return: bb63, unwind unreachable];"###⟩,
    ⟨[], r###"_111 = Arg::value_name::<&str>(move _112, const "RIGHT") -> [return: bb64, unwind unreachable];"###⟩,
    ⟨[r###"_114 = const <Command as clap::Subcommand>::augment_subcommands::promoted[6];"###], r###"_113 = ArgAction::takes_values(move _114) -> [return: bb65, unwind unreachable];"###⟩,
    ⟨[], r###"_110 = Arg::required(move _111, move _113) -> [return: bb66, unwind unreachable];"###⟩,
    ⟨[], r###"_116 = clap::builder::_infer_ValueParser_for::<std::string::String>::new() -> [return: bb67, unwind unreachable];"###⟩,
    ⟨[r###"_123 = &_116;"###, r###"_122 = &_123;"###, r###"_121 = &_122;"###, r###"_120 = &_121;"###, r###"_119 = &_120;"###, r###"_118 = &_119;"###, r###"_117 = &_118;"###], r###"_115 = <&&&&&&clap::builder::_infer_ValueParser_for<std::string::String> as clap::builder::impl_prelude::_impls_ValueParserFactory>::value_parser(move _117) -> [return: bb68, unwind unreachable];"###⟩,
    ⟨[], r###"_109 = Arg::value_parser::<ValueParser>(move _110, move _115) -> [return: bb69, unwind unreachable];"###⟩,
    ⟨[r###"_124 = Set;"###], r###"_108 = Arg::action::<ArgAction>(move _109, move _124) -> [return: bb70, unwind unreachable];"###⟩,
    ⟨[], r###"_107 = clap::Command::arg::<Arg>(copy _89, copy _108) -> [return: bb71, unwind unreachable];"###⟩,
    ⟨[], r###"_125 = clap::Command::about::<&str>(copy _107, const "Decide whether the two regex languages have a common string") -> [return: bb72, unwind unreachable];"###⟩,
    ⟨[r###"_126 = Option::<&str>::None;"###], r###"_80 = clap::Command::long_about::<Option<&str>>(move _125, move _126) -> [return: bb73, unwind unreachable];"###⟩,
    ⟨[], r###"_79 = clap::Command::subcommand::<clap::Command>(copy _31, move _80) -> [return: bb74, unwind unreachable];"###⟩,
    ⟨[], r###"_129 = clap::Command::new::<&str>(const "includes") -> [return: bb75, unwind unreachable];"###⟩,
    ⟨[], r###"_133 = ArgGroup::new::<&str>(const "Includes") -> [return: bb76, unwind unreachable];"###⟩,
    ⟨[], r###"_132 = ArgGroup::multiple(move _133, const true) -> [return: bb77, unwind unreachable];"###⟩,
    ⟨[], r###"_135 = <Id as From<&str>>::from(const "left") -> [return: bb78, unwind unreachable];"###⟩,
    ⟨[], r###"_136 = <Id as From<&str>>::from(const "right") -> [return: bb79, unwind unreachable];"###⟩,
    ⟨[r###"_134 = [move _135, move _136];"###], r###"_131 = ArgGroup::args::<Id, [Id; 2]>(move _132, copy _134) -> [return: bb80, unwind unreachable];"###⟩,
    ⟨[], r###"_130 = clap::Command::group::<ArgGroup>(copy _129, move _131) -> [return: bb81, unwind unreachable];"###⟩,
    ⟨[], r###"_142 = Arg::new::<&str>(const "left") -> [return: bb82, unwind unreachable];"###⟩,
    ⟨[], r###"_141 = Arg::value_name::<&str>(move _142, const "LEFT") -> [return: bb83, unwind unreachable];"###⟩,
    ⟨[r###"_144 = const <Command as clap::Subcommand>::augment_subcommands::promoted[5];"###], r###"_143 = ArgAction::takes_values(move _144) -> [return: bb84, unwind unreachable];"###⟩,
    ⟨[], r###"_140 = Arg::required(move _141, move _143) -> [return: bb85, unwind unreachable];"###⟩,
    ⟨[], r###"_146 = clap::builder::_infer_ValueParser_for::<std::string::String>::new() -> [return: bb86, unwind unreachable];"###⟩,
    ⟨[r###"_153 = &_146;"###, r###"_152 = &_153;"###, r###"_151 = &_152;"###, r###"_150 = &_151;"###, r###"_149 = &_150;"###, r###"_148 = &_149;"###, r###"_147 = &_148;"###], r###"_145 = <&&&&&&clap::builder::_infer_ValueParser_for<std::string::String> as clap::builder::impl_prelude::_impls_ValueParserFactory>::value_parser(move _147) -> [return: bb87, unwind unreachable];"###⟩,
    ⟨[], r###"_139 = Arg::value_parser::<ValueParser>(move _140, move _145) -> [return: bb88, unwind unreachable];"###⟩,
    ⟨[r###"_154 = Set;"###], r###"_138 = Arg::action::<ArgAction>(move _139, move _154) -> [return: bb89, unwind unreachable];"###⟩,
    ⟨[], r###"_137 = clap::Command::arg::<Arg>(copy _130, copy _138) -> [return: bb90, unwind unreachable];"###⟩,
    ⟨[], r###"_160 = Arg::new::<&str>(const "right") -> [return: bb91, unwind unreachable];"###⟩,
    ⟨[], r###"_159 = Arg::value_name::<&str>(move _160, const "RIGHT") -> [return: bb92, unwind unreachable];"###⟩,
    ⟨[r###"_162 = const <Command as clap::Subcommand>::augment_subcommands::promoted[4];"###], r###"_161 = ArgAction::takes_values(move _162) -> [return: bb93, unwind unreachable];"###⟩,
    ⟨[], r###"_158 = Arg::required(move _159, move _161) -> [return: bb94, unwind unreachable];"###⟩,
    ⟨[], r###"_164 = clap::builder::_infer_ValueParser_for::<std::string::String>::new() -> [return: bb95, unwind unreachable];"###⟩,
    ⟨[r###"_171 = &_164;"###, r###"_170 = &_171;"###, r###"_169 = &_170;"###, r###"_168 = &_169;"###, r###"_167 = &_168;"###, r###"_166 = &_167;"###, r###"_165 = &_166;"###], r###"_163 = <&&&&&&clap::builder::_infer_ValueParser_for<std::string::String> as clap::builder::impl_prelude::_impls_ValueParserFactory>::value_parser(move _165) -> [return: bb96, unwind unreachable];"###⟩,
    ⟨[], r###"_157 = Arg::value_parser::<ValueParser>(move _158, move _163) -> [return: bb97, unwind unreachable];"###⟩,
    ⟨[r###"_172 = Set;"###], r###"_156 = Arg::action::<ArgAction>(move _157, move _172) -> [return: bb98, unwind unreachable];"###⟩,
    ⟨[], r###"_155 = clap::Command::arg::<Arg>(copy _137, copy _156) -> [return: bb99, unwind unreachable];"###⟩,
    ⟨[], r###"_173 = clap::Command::about::<&str>(copy _155, const "Decide whether every left-language string is in the right language") -> [return: bb100, unwind unreachable];"###⟩,
    ⟨[r###"_174 = Option::<&str>::None;"###], r###"_128 = clap::Command::long_about::<Option<&str>>(move _173, move _174) -> [return: bb101, unwind unreachable];"###⟩,
    ⟨[], r###"_127 = clap::Command::subcommand::<clap::Command>(copy _79, move _128) -> [return: bb102, unwind unreachable];"###⟩,
    ⟨[], r###"_177 = clap::Command::new::<&str>(const "equivalent") -> [return: bb103, unwind unreachable];"###⟩,
    ⟨[], r###"_181 = ArgGroup::new::<&str>(const "Equivalent") -> [return: bb104, unwind unreachable];"###⟩,
    ⟨[], r###"_180 = ArgGroup::multiple(move _181, const true) -> [return: bb105, unwind unreachable];"###⟩,
    ⟨[], r###"_183 = <Id as From<&str>>::from(const "left") -> [return: bb106, unwind unreachable];"###⟩,
    ⟨[], r###"_184 = <Id as From<&str>>::from(const "right") -> [return: bb107, unwind unreachable];"###⟩,
    ⟨[r###"_182 = [move _183, move _184];"###], r###"_179 = ArgGroup::args::<Id, [Id; 2]>(move _180, copy _182) -> [return: bb108, unwind unreachable];"###⟩,
    ⟨[], r###"_178 = clap::Command::group::<ArgGroup>(copy _177, move _179) -> [return: bb109, unwind unreachable];"###⟩,
    ⟨[], r###"_190 = Arg::new::<&str>(const "left") -> [return: bb110, unwind unreachable];"###⟩,
    ⟨[], r###"_189 = Arg::value_name::<&str>(move _190, const "LEFT") -> [return: bb111, unwind unreachable];"###⟩,
    ⟨[r###"_192 = const <Command as clap::Subcommand>::augment_subcommands::promoted[3];"###], r###"_191 = ArgAction::takes_values(move _192) -> [return: bb112, unwind unreachable];"###⟩,
    ⟨[], r###"_188 = Arg::required(move _189, move _191) -> [return: bb113, unwind unreachable];"###⟩,
    ⟨[], r###"_194 = clap::builder::_infer_ValueParser_for::<std::string::String>::new() -> [return: bb114, unwind unreachable];"###⟩,
    ⟨[r###"_201 = &_194;"###, r###"_200 = &_201;"###, r###"_199 = &_200;"###, r###"_198 = &_199;"###, r###"_197 = &_198;"###, r###"_196 = &_197;"###, r###"_195 = &_196;"###], r###"_193 = <&&&&&&clap::builder::_infer_ValueParser_for<std::string::String> as clap::builder::impl_prelude::_impls_ValueParserFactory>::value_parser(move _195) -> [return: bb115, unwind unreachable];"###⟩,
    ⟨[], r###"_187 = Arg::value_parser::<ValueParser>(move _188, move _193) -> [return: bb116, unwind unreachable];"###⟩,
    ⟨[r###"_202 = Set;"###], r###"_186 = Arg::action::<ArgAction>(move _187, move _202) -> [return: bb117, unwind unreachable];"###⟩,
    ⟨[], r###"_185 = clap::Command::arg::<Arg>(copy _178, copy _186) -> [return: bb118, unwind unreachable];"###⟩,
    ⟨[], r###"_208 = Arg::new::<&str>(const "right") -> [return: bb119, unwind unreachable];"###⟩,
    ⟨[], r###"_207 = Arg::value_name::<&str>(move _208, const "RIGHT") -> [return: bb120, unwind unreachable];"###⟩,
    ⟨[r###"_210 = const <Command as clap::Subcommand>::augment_subcommands::promoted[2];"###], r###"_209 = ArgAction::takes_values(move _210) -> [return: bb121, unwind unreachable];"###⟩,
    ⟨[], r###"_206 = Arg::required(move _207, move _209) -> [return: bb122, unwind unreachable];"###⟩,
    ⟨[], r###"_212 = clap::builder::_infer_ValueParser_for::<std::string::String>::new() -> [return: bb123, unwind unreachable];"###⟩,
    ⟨[r###"_219 = &_212;"###, r###"_218 = &_219;"###, r###"_217 = &_218;"###, r###"_216 = &_217;"###, r###"_215 = &_216;"###, r###"_214 = &_215;"###, r###"_213 = &_214;"###], r###"_211 = <&&&&&&clap::builder::_infer_ValueParser_for<std::string::String> as clap::builder::impl_prelude::_impls_ValueParserFactory>::value_parser(move _213) -> [return: bb124, unwind unreachable];"###⟩,
    ⟨[], r###"_205 = Arg::value_parser::<ValueParser>(move _206, move _211) -> [return: bb125, unwind unreachable];"###⟩,
    ⟨[r###"_220 = Set;"###], r###"_204 = Arg::action::<ArgAction>(move _205, move _220) -> [return: bb126, unwind unreachable];"###⟩,
    ⟨[], r###"_203 = clap::Command::arg::<Arg>(copy _185, copy _204) -> [return: bb127, unwind unreachable];"###⟩,
    ⟨[], r###"_221 = clap::Command::about::<&str>(copy _203, const "Decide whether the two regex languages are equal") -> [return: bb128, unwind unreachable];"###⟩,
    ⟨[r###"_222 = Option::<&str>::None;"###], r###"_176 = clap::Command::long_about::<Option<&str>>(move _221, move _222) -> [return: bb129, unwind unreachable];"###⟩,
    ⟨[], r###"_175 = clap::Command::subcommand::<clap::Command>(copy _127, move _176) -> [return: bb130, unwind unreachable];"###⟩,
    ⟨[], r###"_225 = clap::Command::new::<&str>(const "syntax") -> [return: bb131, unwind unreachable];"###⟩,
    ⟨[], r###"_226 = clap::Command::about::<&str>(copy _225, const "Print the supported regex subset and semantic notes") -> [return: bb132, unwind unreachable];"###⟩,
    ⟨[r###"_227 = Option::<&str>::None;"###], r###"_224 = clap::Command::long_about::<Option<&str>>(move _226, move _227) -> [return: bb133, unwind unreachable];"###⟩,
    ⟨[], r###"_223 = clap::Command::subcommand::<clap::Command>(copy _175, move _224) -> [return: bb134, unwind unreachable];"###⟩,
    ⟨[], r###"_229 = clap::Command::new::<&str>(const "draw") -> [return: bb135, unwind unreachable];"###⟩,
    ⟨[], r###"_233 = ArgGroup::new::<&str>(const "Draw") -> [return: bb136, unwind unreachable];"###⟩,
    ⟨[], r###"_232 = ArgGroup::multiple(move _233, const true) -> [return: bb137, unwind unreachable];"###⟩,
    ⟨[], r###"_235 = <Id as From<&str>>::from(const "kind") -> [return: bb138, unwind unreachable];"###⟩,
    ⟨[], r###"_236 = <Id as From<&str>>::from(const "regex") -> [return: bb139, unwind unreachable];"###⟩,
    ⟨[r###"_234 = [move _235, move _236];"###], r###"_231 = ArgGroup::args::<Id, [Id; 2]>(move _232, copy _234) -> [return: bb140, unwind unreachable];"###⟩,
    ⟨[], r###"_230 = clap::Command::group::<ArgGroup>(copy _229, move _231) -> [return: bb141, unwind unreachable];"###⟩,
    ⟨[], r###"_242 = Arg::new::<&str>(const "kind") -> [return: bb142, unwind unreachable];"###⟩,
    ⟨[], r###"_241 = Arg::value_name::<&str>(move _242, const "KIND") -> [return: bb143, unwind unreachable];"###⟩,
    ⟨[r###"_244 = const <Command as clap::Subcommand>::augment_subcommands::promoted[1];"###], r###"_243 = ArgAction::takes_values(move _244) -> [return: bb144, unwind unreachable];"###⟩,
    ⟨[], r###"_240 = Arg::required(move _241, move _243) -> [return: bb145, unwind unreachable];"###⟩,
    ⟨[], r###"_246 = clap::builder::_infer_ValueParser_for::<DrawKindArg>::new() -> [return: bb146, unwind unreachable];"###⟩,
    ⟨[r###"_252 = &_246;"###, r###"_251 = &_252;"###, r###"_250 = &_251;"###, r###"_249 = &_250;"###, r###"_248 = &_249;"###, r###"_247 = &_248;"###], r###"_245 = <&&&&&clap::builder::_infer_ValueParser_for<DrawKindArg> as clap::builder::impl_prelude::_impls_ValueEnum>::value_parser(copy _247) -> [return: bb147, unwind unreachable];"###⟩,
    ⟨[], r###"_239 = Arg::value_parser::<EnumValueParser<DrawKindArg>>(move _240, const EnumValueParser::<DrawKindArg>(PhantomData::<DrawKindArg>)) -> [return: bb148, unwind unreachable];"###⟩,
    ⟨[r###"_253 = Set;"###], r###"_238 = Arg::action::<ArgAction>(move _239, move _253) -> [return: bb149, unwind unreachable];"###⟩,
    ⟨[], r###"_255 = Arg::help::<&str>(copy _238, const "Which automaton to render: nfa, dfa, or minimized") -> [return: bb150, unwind unreachable];"###⟩,
    ⟨[r###"_256 = Option::<&str>::None;"###], r###"_254 = Arg::long_help::<Option<&str>>(move _255, move _256) -> [return: bb151, unwind unreachable];"###⟩,
    ⟨[], r###"_237 = clap::Command::arg::<Arg>(copy _230, copy _254) -> [return: bb152, unwind unreachable];"###⟩,
    ⟨[], r###"_262 = Arg::new::<&str>(const "regex") -> [return: bb153, unwind unreachable];"###⟩,
    ⟨[], r###"_261 = Arg::value_name::<&str>(move _262, const "REGEX") -> [return: bb154, unwind unreachable];"###⟩,
    ⟨[r###"_264 = const <Command as clap::Subcommand>::augment_subcommands::promoted[0];"###], r###"_263 = ArgAction::takes_values(move _264) -> [return: bb155, unwind unreachable];"###⟩,
    ⟨[], r###"_260 = Arg::required(move _261, move _263) -> [return: bb156, unwind unreachable];"###⟩,
    ⟨[], r###"_266 = clap::builder::_infer_ValueParser_for::<std::string::String>::new() -> [return: bb157, unwind unreachable];"###⟩,
    ⟨[r###"_273 = &_266;"###, r###"_272 = &_273;"###, r###"_271 = &_272;"###, r###"_270 = &_271;"###, r###"_269 = &_270;"###, r###"_268 = &_269;"###, r###"_267 = &_268;"###], r###"_265 = <&&&&&&clap::builder::_infer_ValueParser_for<std::string::String> as clap::builder::impl_prelude::_impls_ValueParserFactory>::value_parser(move _267) -> [return: bb158, unwind unreachable];"###⟩,
    ⟨[], r###"_259 = Arg::value_parser::<ValueParser>(move _260, move _265) -> [return: bb159, unwind unreachable];"###⟩,
    ⟨[r###"_274 = Set;"###], r###"_258 = Arg::action::<ArgAction>(move _259, move _274) -> [return: bb160, unwind unreachable];"###⟩,
    ⟨[], r###"_276 = Arg::help::<&str>(copy _258, const "The regular expression to draw") -> [return: bb161, unwind unreachable];"###⟩,
    ⟨[r###"_277 = Option::<&str>::None;"###], r###"_275 = Arg::long_help::<Option<&str>>(move _276, move _277) -> [return: bb162, unwind unreachable];"###⟩,
    ⟨[], r###"_257 = clap::Command::arg::<Arg>(copy _237, copy _275) -> [return: bb163, unwind unreachable];"###⟩,
    ⟨[], r###"_278 = clap::Command::about::<&str>(copy _257, const "Draw an NFA, DFA, or minimized DFA as a Graphviz PDF") -> [return: bb164, unwind unreachable];"###⟩,
    ⟨[r###"_279 = Option::<&str>::None;"###], r###"_228 = clap::Command::long_about::<Option<&str>>(move _278, move _279) -> [return: bb165, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = clap::Command::subcommand::<clap::Command>(copy _223, move _228) -> [return: bb166, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli13096 : Body :=
  ⟨13096, 13100, 13105, r###"const <impl at src/main.rs:260:17: 260:27>::augment_subcommands::promoted[0]: &ArgAction = {"###, 1, [
    ⟨[r###"_1 = Set;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli13107 : Body :=
  ⟨13107, 13111, 13116, r###"const <impl at src/main.rs:260:17: 260:27>::augment_subcommands::promoted[1]: &ArgAction = {"###, 1, [
    ⟨[r###"_1 = Set;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli13118 : Body :=
  ⟨13118, 13122, 13127, r###"const <impl at src/main.rs:260:17: 260:27>::augment_subcommands::promoted[2]: &ArgAction = {"###, 1, [
    ⟨[r###"_1 = Set;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli13129 : Body :=
  ⟨13129, 13133, 13138, r###"const <impl at src/main.rs:260:17: 260:27>::augment_subcommands::promoted[3]: &ArgAction = {"###, 1, [
    ⟨[r###"_1 = Set;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli13140 : Body :=
  ⟨13140, 13144, 13149, r###"const <impl at src/main.rs:260:17: 260:27>::augment_subcommands::promoted[4]: &ArgAction = {"###, 1, [
    ⟨[r###"_1 = Set;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli13151 : Body :=
  ⟨13151, 13155, 13160, r###"const <impl at src/main.rs:260:17: 260:27>::augment_subcommands::promoted[5]: &ArgAction = {"###, 1, [
    ⟨[r###"_1 = Set;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli13162 : Body :=
  ⟨13162, 13166, 13171, r###"const <impl at src/main.rs:260:17: 260:27>::augment_subcommands::promoted[6]: &ArgAction = {"###, 1, [
    ⟨[r###"_1 = Set;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli13173 : Body :=
  ⟨13173, 13177, 13182, r###"const <impl at src/main.rs:260:17: 260:27>::augment_subcommands::promoted[7]: &ArgAction = {"###, 1, [
    ⟨[r###"_1 = Set;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli13184 : Body :=
  ⟨13184, 13188, 13193, r###"const <impl at src/main.rs:260:17: 260:27>::augment_subcommands::promoted[8]: &ArgAction = {"###, 1, [
    ⟨[r###"_1 = Set;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli13195 : Body :=
  ⟨13195, 13199, 13204, r###"const <impl at src/main.rs:260:17: 260:27>::augment_subcommands::promoted[9]: &ArgAction = {"###, 1, [
    ⟨[r###"_1 = Set;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli13206 : Body :=
  ⟨13206, 13210, 13215, r###"const <impl at src/main.rs:260:17: 260:27>::augment_subcommands::promoted[10]: &ArgAction = {"###, 1, [
    ⟨[r###"_1 = Set;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli14907 : Body :=
  ⟨14907, 14932, 15045, r###"fn <impl at src/main.rs:260:17: 260:27>::has_subcommand(_1: &str) -> bool {"###, 1, [
    ⟨[r###"_3 = const <Command as clap::Subcommand>::has_subcommand::promoted[6];"###, r###"_4 = &_1;"###], r###"_2 = <&str as PartialEq>::eq(move _3, move _4) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _2) -> [0: bb3, otherwise: bb2];"###⟩,
    ⟨[r###"_0 = const true;"###], r###"goto -> bb22;"###⟩,
    ⟨[r###"_6 = const <Command as clap::Subcommand>::has_subcommand::promoted[5];"###, r###"_7 = &_1;"###], r###"_5 = <&str as PartialEq>::eq(move _6, move _7) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _5) -> [0: bb6, otherwise: bb5];"###⟩,
    ⟨[r###"_0 = const true;"###], r###"goto -> bb22;"###⟩,
    ⟨[r###"_9 = const <Command as clap::Subcommand>::has_subcommand::promoted[4];"###, r###"_10 = &_1;"###], r###"_8 = <&str as PartialEq>::eq(move _9, move _10) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _8) -> [0: bb9, otherwise: bb8];"###⟩,
    ⟨[r###"_0 = const true;"###], r###"goto -> bb22;"###⟩,
    ⟨[r###"_12 = const <Command as clap::Subcommand>::has_subcommand::promoted[3];"###, r###"_13 = &_1;"###], r###"_11 = <&str as PartialEq>::eq(move _12, move _13) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _11) -> [0: bb12, otherwise: bb11];"###⟩,
    ⟨[r###"_0 = const true;"###], r###"goto -> bb22;"###⟩,
    ⟨[r###"_15 = const <Command as clap::Subcommand>::has_subcommand::promoted[2];"###, r###"_16 = &_1;"###], r###"_14 = <&str as PartialEq>::eq(move _15, move _16) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _14) -> [0: bb15, otherwise: bb14];"###⟩,
    ⟨[r###"_0 = const true;"###], r###"goto -> bb22;"###⟩,
    ⟨[r###"_18 = const <Command as clap::Subcommand>::has_subcommand::promoted[1];"###, r###"_19 = &_1;"###], r###"_17 = <&str as PartialEq>::eq(move _18, move _19) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _17) -> [0: bb18, otherwise: bb17];"###⟩,
    ⟨[r###"_0 = const true;"###], r###"goto -> bb22;"###⟩,
    ⟨[r###"_21 = const <Command as clap::Subcommand>::has_subcommand::promoted[0];"###, r###"_22 = &_1;"###], r###"_20 = <&str as PartialEq>::eq(move _21, move _22) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _20) -> [0: bb21, otherwise: bb20];"###⟩,
    ⟨[r###"_0 = const true;"###], r###"goto -> bb22;"###⟩,
    ⟨[r###"_0 = const false;"###], r###"goto -> bb22;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli15047 : Body :=
  ⟨15047, 15051, 15056, r###"const <impl at src/main.rs:260:17: 260:27>::has_subcommand::promoted[0]: &&str = {"###, 1, [
    ⟨[r###"_1 = const "draw";"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli15062 : Body :=
  ⟨15062, 15066, 15071, r###"const <impl at src/main.rs:260:17: 260:27>::has_subcommand::promoted[1]: &&str = {"###, 1, [
    ⟨[r###"_1 = const "syntax";"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli15077 : Body :=
  ⟨15077, 15081, 15086, r###"const <impl at src/main.rs:260:17: 260:27>::has_subcommand::promoted[2]: &&str = {"###, 1, [
    ⟨[r###"_1 = const "equivalent";"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli15092 : Body :=
  ⟨15092, 15096, 15101, r###"const <impl at src/main.rs:260:17: 260:27>::has_subcommand::promoted[3]: &&str = {"###, 1, [
    ⟨[r###"_1 = const "includes";"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli15107 : Body :=
  ⟨15107, 15111, 15116, r###"const <impl at src/main.rs:260:17: 260:27>::has_subcommand::promoted[4]: &&str = {"###, 1, [
    ⟨[r###"_1 = const "overlap";"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli15122 : Body :=
  ⟨15122, 15126, 15131, r###"const <impl at src/main.rs:260:17: 260:27>::has_subcommand::promoted[5]: &&str = {"###, 1, [
    ⟨[r###"_1 = const "match";"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli15137 : Body :=
  ⟨15137, 15141, 15146, r###"const <impl at src/main.rs:260:17: 260:27>::has_subcommand::promoted[6]: &&str = {"###, 1, [
    ⟨[r###"_1 = const "empty";"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli15152 : Body :=
  ⟨15152, 15155, 15159, r###"const RESERVED_SUBCOMMAND_NAMES: [&str; 7] = {"###, 1, [
    ⟨[r###"_0 = [const "empty", const "match", const "overlap", const "includes", const "equivalent", const "syntax", const "draw"];"###], r###"return;"###⟩]⟩

def cli15191 : Body :=
  ⟨15191, 15305, 15537, r###"fn expand_benchmark_file(_1: &[std::string::String]) -> Result<Option<Vec<std::string::String>>, std::string::String> {"###, 1, [
    ⟨[r###"_3 = PtrMetadata(copy _1);"###, r###"_2 = Lt(move _3, const 2_usize);"###], r###"switchInt(move _2) -> [0: bb2, otherwise: bb1];"###⟩,
    ⟨[r###"_4 = Option::<Vec<std::string::String>>::None;"###, r###"_0 = Result::<Option<Vec<std::string::String>>, std::string::String>::Ok(move _4);"###], r###"goto -> bb45;"###⟩,
    ⟨[], r###"_6 = core::slice::<impl [std::string::String]>::last(copy _1) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = Option::<&std::string::String>::unwrap(move _6) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_9 = const expand_benchmark_file::promoted[0];"###, r###"_8 = move _9 as &[&str] (PointerCoercion(Unsize, Implicit));"###], r###"_11 = std::string::String::as_str(copy _5) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_10 = &_11;"###], r###"_7 = core::slice::<impl [&str]>::contains(move _8, copy _10) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _7) -> [0: bb8, otherwise: bb7];"###⟩,
    ⟨[r###"_12 = Option::<Vec<std::string::String>>::None;"###, r###"_0 = Result::<Option<Vec<std::string::String>>, std::string::String>::Ok(move _12);"###], r###"goto -> bb45;"###⟩,
    ⟨[], r###"_14 = Path::new::<std::string::String>(copy _5) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[], r###"_13 = Path::is_file(copy _14) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _13) -> [0: bb12, otherwise: bb11];"###⟩,
    ⟨[], r###"_19 = std::fs::read_to_string::<&std::string::String>(copy _5) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[r###"_15 = Option::<Vec<std::string::String>>::None;"###, r###"_0 = Result::<Option<Vec<std::string::String>>, std::string::String>::Ok(move _15);"###], r###"goto -> bb45;"###⟩,
    ⟨[r###"_21 = &_5;"###, r###"_20 = {closure@src/main.rs:325:18: 325:25} { candidate: move _21 };"###], r###"_18 = Result::<std::string::String, std::io::Error>::map_err::<std::string::String, {closure@src/main.rs:325:18: 325:25}>(move _19, move _20) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"_17 = <Result<std::string::String, std::string::String> as Try>::branch(move _18) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_22 = discriminant(_17);"###], r###"switchInt(move _22) -> [0: bb17, 1: bb18, otherwise: bb16];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_24 = move ((_17 as Continue).0: std::string::String);"###, r###"_16 = move _24;"###, r###"_27 = &_16;"###], r###"_26 = <std::string::String as Deref>::deref(copy _27) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_23 = move ((_17 as Break).0: std::result::Result<!, std::string::String>);"###], r###"_0 = <Result<Option<Vec<std::string::String>>, std::string::String> as FromResidual<Result<!, std::string::String>>>::from_residual(copy _23) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[], r###"_25 = strip_comment_lines(copy _26) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_33 = &_25;"###], r###"_32 = <std::string::String as Deref>::deref(copy _33) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[], r###"_31 = tokenize_args(copy _32) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[r###"_35 = &_5;"###, r###"_34 = {closure@src/main.rs:328:18: 328:25} { candidate: move _35 };"###], r###"_30 = Result::<Vec<std::string::String>, std::string::String>::map_err::<std::string::String, {closure@src/main.rs:328:18: 328:25}>(move _31, move _34) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[], r###"_29 = <Result<Vec<std::string::String>, std::string::String> as Try>::branch(move _30) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_36 = discriminant(_29);"###], r###"switchInt(move _36) -> [0: bb25, 1: bb26, otherwise: bb16];"###⟩,
    ⟨[r###"_38 = move ((_29 as Continue).0: std::vec::Vec<std::string::String>);"###, r###"_28 = move _38;"###, r###"_40 = &_28;"###], r###"_39 = Vec::<std::string::String>::is_empty(move _40) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[r###"_37 = move ((_29 as Break).0: std::result::Result<!, std::string::String>);"###], r###"_0 = <Result<Option<Vec<std::string::String>>, std::string::String> as FromResidual<Result<!, std::string::String>>>::from_residual(copy _37) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _39) -> [0: bb33, otherwise: bb28];"###⟩,
    ⟨[r###"_45 = &_5;"###, r###"_44 = (move _45,);"###, r###"_70 = no_retag copy (_44.0: &&std::string::String);"###], r###"_47 = core::fmt::rt::Argument::<'_>::new_display::<&std::string::String>(copy _70) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[r###"_46 = [move _47];"###, r###"_48 = const b"\x10benchmark file \'\xc0:\' has no command left after stripping comment/header lines\x00";"###, r###"_49 = &_46;"###], r###"_43 = Arguments::<'_>::new::<78, 1>(move _48, copy _49) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[], r###"_42 = format(move _43) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"_41 = must_use::<std::string::String>(move _42) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Option<Vec<std::string::String>>, std::string::String>::Err(move _41);"###], r###"drop(_28) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[r###"_53 = PtrMetadata(copy _1);"###, r###"_54 = SubWithOverflow(copy _53, const 1_usize);"###], r###"assert(!move (_54.1: bool), "attempt to compute `{} - {}`, which would overflow", move _53, const 1_usize) -> [success: bb34, unwind unreachable];"###⟩,
    ⟨[r###"_52 = move (_54.0: usize);"###, r###"_56 = &_28;"###], r###"_55 = Vec::<std::string::String>::len(move _56) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨[r###"_57 = AddWithOverflow(copy _52, copy _55);"###], r###"assert(!move (_57.1: bool), "attempt to compute `{} + {}`, which would overflow", move _52, move _55) -> [success: bb36, unwind unreachable];"###⟩,
    ⟨[r###"_51 = move (_57.0: usize);"###], r###"_50 = Vec::<std::string::String>::with_capacity(move _51) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[r###"_59 = &mut _50;"###, r###"_63 = PtrMetadata(copy _1);"###, r###"_64 = SubWithOverflow(copy _63, const 1_usize);"###], r###"assert(!move (_64.1: bool), "attempt to compute `{} - {}`, which would overflow", move _63, const 1_usize) -> [success: bb38, unwind unreachable];"###⟩,
    ⟨[r###"_62 = move (_64.0: usize);"###, r###"_61 = RangeTo::<usize> { end: move _62 };"###], r###"_60 = <[std::string::String] as std::ops::Index<RangeTo<usize>>>::index(copy _1, move _61) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨[], r###"_58 = Vec::<std::string::String>::extend_from_slice(move _59, copy _60) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[r###"_66 = &mut _50;"###, r###"_67 = move _28;"###], r###"_65 = <Vec<std::string::String> as Extend<std::string::String>>::extend::<Vec<std::string::String>>(move _66, move _67) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[r###"_69 = move _50;"###, r###"_68 = Option::<Vec<std::string::String>>::Some(move _69);"###, r###"_0 = Result::<Option<Vec<std::string::String>>, std::string::String>::Ok(move _68);"###], r###"drop(_25) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_16) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_25) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_16) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli15547 : Body :=
  ⟨15547, 15551, 15556, r###"const expand_benchmark_file::promoted[0]: &[&str; 7] = {"###, 1, [
    ⟨[r###"_1 = const RESERVED_SUBCOMMAND_NAMES;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli15558 : Body :=
  ⟨15558, 15581, 15616, r###"fn expand_benchmark_file::{closure#0}(_1: {closure@src/main.rs:325:18: 325:25}, _2: std::io::Error) -> std::string::String {"###, 1, [
    ⟨[r###"_12 = no_retag copy (_1.0: &&std::string::String);"###, r###"_6 = &_2;"###, r###"_5 = (copy _12, move _6);"###, r###"_13 = no_retag copy (_5.0: &&std::string::String);"###], r###"_8 = core::fmt::rt::Argument::<'_>::new_display::<&std::string::String>(copy _13) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_14 = no_retag copy (_5.1: &std::io::Error);"###], r###"_9 = core::fmt::rt::Argument::<'_>::new_display::<std::io::Error>(copy _14) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_7 = [move _8, move _9];"###, r###"_10 = const b"\x1fcould not read benchmark file \'\xc0\x03\': \xc0\x00";"###, r###"_11 = &_7;"###], r###"_4 = Arguments::<'_>::new::<39, 2>(move _10, copy _11) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = format(move _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = must_use::<std::string::String>(move _3) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_2) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli15624 : Body :=
  ⟨15624, 15647, 15682, r###"fn expand_benchmark_file::{closure#1}(_1: {closure@src/main.rs:328:18: 328:25}, _2: std::string::String) -> std::string::String {"###, 1, [
    ⟨[r###"_12 = no_retag copy (_1.0: &&std::string::String);"###, r###"_6 = &_2;"###, r###"_5 = (copy _12, move _6);"###, r###"_13 = no_retag copy (_5.0: &&std::string::String);"###], r###"_8 = core::fmt::rt::Argument::<'_>::new_display::<&std::string::String>(copy _13) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_14 = no_retag copy (_5.1: &std::string::String);"###], r###"_9 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _14) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_7 = [move _8, move _9];"###, r###"_10 = const b"\x13in benchmark file \'\xc0\x03\': \xc0\x00";"###, r###"_11 = &_7;"###], r###"_4 = Arguments::<'_>::new::<27, 2>(move _10, copy _11) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = format(move _4) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = must_use::<std::string::String>(move _3) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_2) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli15689 : Body :=
  ⟨15689, 15769, 15978, r###"fn rewrite_draw_option(_1: &[std::string::String]) -> Vec<std::string::String> {"###, 1, [
    ⟨[r###"_4 = PtrMetadata(copy _1);"###, r###"_5 = AddWithOverflow(copy _4, const 1_usize);"###], r###"assert(!move (_5.1: bool), "attempt to compute `{} + {}`, which would overflow", move _4, const 1_usize) -> [success: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_3 = move (_5.0: usize);"###], r###"_2 = Vec::<std::string::String>::with_capacity(move _3) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_6 = const 0_usize;"###, r###"_7 = const false;"###], r###"goto -> bb3;"###⟩,
    ⟨[r###"_9 = copy _6;"###, r###"_10 = PtrMetadata(copy _1);"###, r###"_8 = Lt(move _9, move _10);"###], r###"switchInt(move _8) -> [0: bb38, otherwise: bb4];"###⟩,
    ⟨[r###"_12 = copy _6;"###, r###"_13 = PtrMetadata(copy _1);"###, r###"_14 = Lt(copy _12, copy _13);"###], r###"assert(move _14, "index out of bounds: the length is {} but the index is {}", move _13, copy _12) -> [success: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_11 = &(*_1)[_12];"###, r###"_15 = copy _7;"###], r###"switchInt(move _15) -> [0: bb6, otherwise: bb34];"###⟩,
    ⟨[], r###"_17 = <std::string::String as Deref>::deref(copy _11) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[], r###"_16 = core::str::<impl str>::strip_prefix::<&str>(copy _17, const "--draw=") -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_18 = discriminant(_16);"###], r###"switchInt(move _18) -> [1: bb9, 0: bb17, otherwise: bb39];"###⟩,
    ⟨[r###"_19 = copy ((_16 as Some).0: &str);"###, r###"_21 = &mut _2;"###, r###"_23 = const "draw";"###], r###"_22 = <str as ToOwned>::to_owned(move _23) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[], r###"_20 = Vec::<std::string::String>::push(move _21, move _22) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[], r###"_24 = core::str::<impl str>::is_empty(copy _19) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _24) -> [0: bb13, otherwise: bb15];"###⟩,
    ⟨[r###"_26 = &mut _2;"###], r###"_27 = <str as ToOwned>::to_owned(copy _19) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[], r###"_25 = Vec::<std::string::String>::push(move _26, move _27) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_7 = const true;"###, r###"_28 = AddWithOverflow(copy _6, const 1_usize);"###], r###"assert(!move (_28.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _6, const 1_usize) -> [success: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move (_28.0: usize);"###], r###"goto -> bb3;"###⟩,
    ⟨[r###"_30 = &_11;"###, r###"_31 = const rewrite_draw_option::promoted[0];"###], r###"_29 = <&std::string::String as PartialEq<&str>>::eq(move _30, move _31) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _29) -> [0: bb34, otherwise: bb19];"###⟩,
    ⟨[r###"_34 = copy _6;"###, r###"_35 = AddWithOverflow(copy _34, const 1_usize);"###], r###"assert(!move (_35.1: bool), "attempt to compute `{} + {}`, which would overflow", move _34, const 1_usize) -> [success: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_33 = move (_35.0: usize);"###, r###"_36 = PtrMetadata(copy _1);"###, r###"_32 = Lt(move _33, move _36);"###], r###"switchInt(move _32) -> [0: bb34, otherwise: bb21];"###⟩,
    ⟨[r###"_41 = copy _6;"###, r###"_42 = AddWithOverflow(copy _41, const 1_usize);"###], r###"assert(!move (_42.1: bool), "attempt to compute `{} + {}`, which would overflow", move _41, const 1_usize) -> [success: bb22, unwind unreachable];"###⟩,
    ⟨[r###"_40 = move (_42.0: usize);"###, r###"_43 = PtrMetadata(copy _1);"###, r###"_44 = Lt(copy _40, copy _43);"###], r###"assert(move _44, "index out of bounds: the length is {} but the index is {}", move _43, copy _40) -> [success: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_39 = &(*_1)[_40];"###], r###"_38 = <std::string::String as Deref>::deref(move _39) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[], r###"_37 = core::str::<impl str>::starts_with::<char>(copy _38, const '-') -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _37) -> [0: bb26, otherwise: bb34];"###⟩,
    ⟨[r###"_46 = &mut _2;"###, r###"_48 = const "draw";"###], r###"_47 = <str as ToOwned>::to_owned(move _48) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[], r###"_45 = Vec::<std::string::String>::push(move _46, move _47) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[r###"_50 = &mut _2;"###, r###"_54 = copy _6;"###, r###"_55 = AddWithOverflow(copy _54, const 1_usize);"###], r###"assert(!move (_55.1: bool), "attempt to compute `{} + {}`, which would overflow", move _54, const 1_usize) -> [success: bb29, unwind unreachable];"###⟩,
    ⟨[r###"_53 = move (_55.0: usize);"###, r###"_56 = PtrMetadata(copy _1);"###, r###"_57 = Lt(copy _53, copy _56);"###], r###"assert(move _57, "index out of bounds: the length is {} but the index is {}", move _56, copy _53) -> [success: bb30, unwind unreachable];"###⟩,
    ⟨[r###"_52 = &(*_1)[_53];"###], r###"_51 = <std::string::String as Clone>::clone(move _52) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"_49 = Vec::<std::string::String>::push(move _50, move _51) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[r###"_7 = const true;"###, r###"_58 = AddWithOverflow(copy _6, const 2_usize);"###], r###"assert(!move (_58.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _6, const 2_usize) -> [success: bb33, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move (_58.0: usize);"###], r###"goto -> bb3;"###⟩,
    ⟨[r###"_60 = &mut _2;"###], r###"_61 = <std::string::String as Clone>::clone(copy _11) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨[], r###"_59 = Vec::<std::string::String>::push(move _60, move _61) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[r###"_62 = AddWithOverflow(copy _6, const 1_usize);"###], r###"assert(!move (_62.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _6, const 1_usize) -> [success: bb37, unwind unreachable];"###⟩,
    ⟨[r###"_6 = move (_62.0: usize);"###], r###"goto -> bb3;"###⟩,
    ⟨[r###"_0 = move _2;"###], r###"return;"###⟩,
    ⟨[], r###"unreachable;"###⟩]⟩

def cli15988 : Body :=
  ⟨15988, 15992, 15997, r###"const rewrite_draw_option::promoted[0]: &&str = {"###, 1, [
    ⟨[r###"_1 = const "--draw";"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli16003 : Body :=
  ⟨16003, 16013, 16042, r###"fn strip_comment_lines(_1: &str) -> std::string::String {"###, 1, [
    ⟨[], r###"_6 = core::str::<impl str>::lines(copy _1) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = <std::str::Lines<'_> as Iterator>::filter::<{closure@src/main.rs:378:17: 378:23}>(move _6, const ZeroSized: {closure@src/main.rs:378:17: 378:23}) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_4 = <Filter<std::str::Lines<'_>, {closure@src/main.rs:378:17: 378:23}> as Iterator>::collect::<Vec<&str>>(move _5) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_3 = &_4;"###], r###"_2 = <Vec<&str> as Deref>::deref(move _3) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_7 = const "\n";"###], r###"_0 = std::slice::<impl [&str]>::join::<&str>(copy _2, move _7) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_4) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli16048 : Body :=
  ⟨16048, 16055, 16068, r###"fn strip_comment_lines::{closure#0}(_1: &mut {closure@src/main.rs:378:17: 378:23}, _2: &&str) -> bool {"###, 1, [
    ⟨[r###"_5 = no_retag copy (*_2);"###], r###"_4 = core::str::<impl str>::trim_start(copy _5) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = core::str::<impl str>::starts_with::<char>(copy _4, const '#') -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Not(move _3);"###], r###"return;"###⟩]⟩

def cli16070 : Body :=
  ⟨16070, 16152, 16376, r###"fn tokenize_args(_1: &str) -> Result<Vec<std::string::String>, std::string::String> {"###, 1, [
    ⟨[r###"_52 = const false;"###], r###"_2 = Vec::<std::string::String>::new() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = std::string::String::new() -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_52 = const true;"###, r###"_4 = const false;"###], r###"_5 = core::str::<impl str>::chars(copy _1) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_8 = &mut _5;"###], r###"_7 = <Chars<'_> as Iterator>::next(move _8) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_9 = discriminant(_7);"###], r###"switchInt(move _9) -> [1: bb5, 0: bb37, otherwise: bb16];"###⟩,
    ⟨[r###"_10 = copy ((_7 as Some).0: char);"###], r###"_11 = char::methods::<impl char>::is_whitespace(copy _10) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _11) -> [0: bb11, otherwise: bb7];"###⟩,
    ⟨[r###"_12 = copy _4;"###], r###"switchInt(move _12) -> [0: bb3, otherwise: bb8];"###⟩,
    ⟨[r###"_14 = &mut _2;"###, r###"_16 = &mut _3;"###], r###"_15 = std::mem::take::<std::string::String>(copy _16) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[], r###"_13 = Vec::<std::string::String>::push(move _14, move _15) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_4 = const false;"###], r###"goto -> bb3;"###⟩,
    ⟨[r###"_17 = Eq(copy _10, const '\'');"###], r###"switchInt(move _17) -> [0: bb13, otherwise: bb12];"###⟩,
    ⟨[r###"_4 = const true;"###], r###"goto -> bb14;"###⟩,
    ⟨[r###"_25 = Eq(copy _10, const '"');"###], r###"switchInt(move _25) -> [0: bb22, otherwise: bb21];"###⟩,
    ⟨[r###"_19 = &mut _5;"###], r###"_18 = <Chars<'_> as Iterator>::next(move _19) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_20 = discriminant(_18);"###], r###"switchInt(move _20) -> [0: bb18, 1: bb17, otherwise: bb16];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[], r###"switchInt(copy ((_18 as Some).0: char)) -> [39: bb3, otherwise: bb19];"###⟩,
    ⟨[r###"_24 = const "unterminated ' quote";"###], r###"_23 = <str as ToOwned>::to_owned(move _24) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_21 = copy ((_18 as Some).0: char);"###, r###"_22 = &mut _3;"###], r###"_6 = std::string::String::push(move _22, copy _21) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Vec<std::string::String>, std::string::String>::Err(move _23);"###], r###"goto -> bb41;"###⟩,
    ⟨[r###"_4 = const true;"###], r###"goto -> bb23;"###⟩,
    ⟨[r###"_4 = const true;"###, r###"_46 = &mut _3;"###], r###"_45 = std::string::String::push(move _46, copy _10) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_27 = &mut _5;"###], r###"_26 = <Chars<'_> as Iterator>::next(move _27) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_28 = discriminant(_26);"###], r###"switchInt(move _28) -> [0: bb26, 1: bb25, otherwise: bb16];"###⟩,
    ⟨[], r###"switchInt(copy ((_26 as Some).0: char)) -> [34: bb3, 92: bb28, otherwise: bb27];"###⟩,
    ⟨[r###"_44 = const "unterminated \" quote";"###], r###"_43 = <str as ToOwned>::to_owned(move _44) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[r###"_41 = copy ((_26 as Some).0: char);"###, r###"_42 = &mut _3;"###], r###"_6 = std::string::String::push(move _42, copy _41) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_30 = &mut _5;"###], r###"_29 = <Chars<'_> as Iterator>::next(move _30) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[r###"_31 = discriminant(_29);"###], r###"switchInt(move _31) -> [0: bb31, 1: bb30, otherwise: bb16];"###⟩,
    ⟨[], r###"switchInt(copy ((_29 as Some).0: char)) -> [34: bb33, 92: bb33, otherwise: bb32];"###⟩,
    ⟨[r###"_40 = const "unterminated \" quote";"###], r###"_39 = <str as ToOwned>::to_owned(move _40) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨[r###"_34 = copy ((_29 as Some).0: char);"###, r###"_36 = &mut _3;"###], r###"_35 = std::string::String::push(move _36, const '\\') -> [return: bb34, unwind unreachable];"###⟩,
    ⟨[r###"_32 = copy ((_29 as Some).0: char);"###, r###"_33 = &mut _3;"###], r###"_6 = std::string::String::push(move _33, copy _32) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_38 = &mut _3;"###], r###"_37 = std::string::String::push(move _38, copy _34) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<Vec<std::string::String>, std::string::String>::Err(move _39);"###], r###"goto -> bb41;"###⟩,
    ⟨[r###"_0 = Result::<Vec<std::string::String>, std::string::String>::Err(move _43);"###], r###"goto -> bb41;"###⟩,
    ⟨[r###"_47 = copy _4;"###], r###"switchInt(move _47) -> [0: bb39, otherwise: bb38];"###⟩,
    ⟨[r###"_49 = &mut _2;"###, r###"_52 = const false;"###, r###"_50 = move _3;"###], r###"_48 = Vec::<std::string::String>::push(move _49, move _50) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨[r###"_51 = move _2;"###, r###"_0 = Result::<Vec<std::string::String>, std::string::String>::Ok(move _51);"###], r###"switchInt(copy _52) -> [0: bb40, otherwise: bb44];"###⟩,
    ⟨[r###"_52 = const false;"###], r###"goto -> bb43;"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨[r###"_52 = const false;"###], r###"drop(_2) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb40, unwind unreachable];"###⟩]⟩

def cli18819 : Body :=
  ⟨18819, 18904, 19045, r###"fn patch_json_number(_1: &mut std::string::String, _2: &str, _3: u128, _4: u128) -> Result<(), (u8, std::string::String)> {"###, 1, [
    ⟨[r###"_9 = &_2;"###, r###"_10 = &_3;"###, r###"_8 = (move _9, move _10);"###, r###"_51 = no_retag copy (_8.0: &&str);"###], r###"_12 = core::fmt::rt::Argument::<'_>::new_display::<&str>(copy _51) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_52 = no_retag copy (_8.1: &u128);"###], r###"_13 = core::fmt::rt::Argument::<'_>::new_display::<u128>(copy _52) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_11 = [move _12, move _13];"###, r###"_14 = const b"\x01\"\xc0\x03\": \xc0\x00";"###, r###"_15 = &_11;"###], r###"_7 = Arguments::<'_>::new::<9, 2>(move _14, copy _15) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[], r###"_6 = format(move _7) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = must_use::<std::string::String>(move _6) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_20 = &_2;"###, r###"_21 = &_4;"###, r###"_19 = (move _20, move _21);"###, r###"_53 = no_retag copy (_19.0: &&str);"###], r###"_23 = core::fmt::rt::Argument::<'_>::new_display::<&str>(copy _53) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_54 = no_retag copy (_19.1: &u128);"###], r###"_24 = core::fmt::rt::Argument::<'_>::new_display::<u128>(copy _54) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_22 = [move _23, move _24];"###, r###"_25 = const b"\x01\"\xc0\x03\": \xc0\x00";"###, r###"_26 = &_22;"###], r###"_18 = Arguments::<'_>::new::<9, 2>(move _25, copy _26) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"_17 = format(move _18) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[], r###"_16 = must_use::<std::string::String>(move _17) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[r###"_40 = &(*_1);"###], r###"_39 = <std::string::String as Deref>::deref(move _40) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[r###"_33 = [move _34];"###, r###"_35 = const b"2internal error while finalizing JSON timing field \xc0\x00";"###, r###"_36 = &_33;"###], r###"_30 = Arguments::<'_>::new::<53, 1>(move _35, copy _36) -> [return: bb12, unwind unreachable];"###⟩,
    ⟨[], r###"_29 = format(move _30) -> [return: bb13, unwind unreachable];"###⟩,
    ⟨[], r###"_28 = must_use::<std::string::String>(move _29) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_27 = (const INTERNAL_ERROR_EXIT, move _28);"###, r###"_0 = Result::<(), (u8, std::string::String)>::Err(move _27);"###], r###"drop(_16) -> [return: bb24, unwind unreachable];"###⟩,
    ⟨[r###"_41 = &_5;"###], r###"_38 = core::str::<impl str>::find::<&std::string::String>(copy _39, move _41) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[r###"_42 = discriminant(_38);"###], r###"switchInt(move _42) -> [1: bb17, 0: bb18, otherwise: bb26];"###⟩,
    ⟨[r###"_37 = copy ((_38 as Some).0: usize);"###, r###"_47 = &_5;"###], r###"_46 = std::string::String::len(move _47) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[r###"_32 = &_2;"###, r###"_31 = (move _32,);"###, r###"_55 = no_retag copy (_31.0: &&str);"###], r###"_34 = core::fmt::rt::Argument::<'_>::new_debug::<&str>(copy _55) -> [return: bb11, unwind unreachable];"###⟩,
    ⟨[r###"_48 = AddWithOverflow(copy _37, copy _46);"###], r###"assert(!move (_48.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _37, move _46) -> [success: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_45 = move (_48.0: usize);"###, r###"_44 = std::ops::Range::<usize> { start: copy _37, end: move _45 };"###, r###"_50 = &_16;"###], r###"_49 = <std::string::String as Deref>::deref(copy _50) -> [return: bb21, unwind unreachable];"###⟩,
    ⟨[], r###"_43 = std::string::String::replace_range::<std::ops::Range<usize>>(copy _1, move _44, copy _49) -> [return: bb22, unwind unreachable];"###⟩,
    ⟨[r###"_0 = Result::<(), (u8, std::string::String)>::Ok(const ());"###], r###"drop(_16) -> [return: bb23, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_5) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_5) -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[], r###"unreachable;"###⟩]⟩

def cli19058 : Body :=
  ⟨19058, 19095, 19156, r###"fn render_timing_line(_1: &Timings) -> std::string::String {"###, 1, [
    ⟨[r###"_5 = &((*_1).0: u128);"###, r###"_6 = &((*_1).1: u128);"###, r###"_7 = &((*_1).2: u128);"###, r###"_8 = &((*_1).3: u128);"###, r###"_9 = &((*_1).4: u128);"###, r###"_10 = &((*_1).5: u128);"###, r###"_11 = &((*_1).6: u128);"###, r###"_4 = (move _5, move _6, move _7, move _8, move _9, move _10, move _11);"###, r###"_22 = no_retag copy (_4.0: &u128);"###], r###"_13 = core::fmt::rt::Argument::<'_>::new_display::<u128>(copy _22) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_23 = no_retag copy (_4.1: &u128);"###], r###"_14 = core::fmt::rt::Argument::<'_>::new_display::<u128>(copy _23) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_24 = no_retag copy (_4.2: &u128);"###], r###"_15 = core::fmt::rt::Argument::<'_>::new_display::<u128>(copy _24) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_25 = no_retag copy (_4.3: &u128);"###], r###"_16 = core::fmt::rt::Argument::<'_>::new_display::<u128>(copy _25) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[r###"_26 = no_retag copy (_4.4: &u128);"###], r###"_17 = core::fmt::rt::Argument::<'_>::new_display::<u128>(copy _26) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[r###"_27 = no_retag copy (_4.5: &u128);"###], r###"_18 = core::fmt::rt::Argument::<'_>::new_display::<u128>(copy _27) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[r###"_28 = no_retag copy (_4.6: &u128);"###], r###"_19 = core::fmt::rt::Argument::<'_>::new_display::<u128>(copy _28) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_12 = [move _13, move _14, move _15, move _16, move _17, move _18, move _19];"###, r###"_20 = const b"\x0etiming: parse=\xc0\x0b ms, build=\xc0\r ms, backend=\xc0\r ms, extract=\xc0\x0e ms, validate=\xc0\x0c ms, render=\xc0\x0b ms, total=\xc0\x03 ms\x00";"###, r###"_21 = &_12;"###], r###"_3 = Arguments::<'_>::new::<107, 7>(move _20, copy _21) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[], r###"_2 = format(move _3) -> [return: bb9, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = must_use::<std::string::String>(move _2) -> [return: bb10, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli19536 : Body :=
  ⟨19536, 19899, 20540, r###"fn render_text(_1: &regexrel::Report, _2: bool) -> std::string::String {"###, 1, [
    ⟨[], r###"_4 = Box::<[std::string::String; 1]>::new_uninit() -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_7 = copy ((*_1).4: regexrel::Verdict);"###], r###"_6 = Verdict::as_str(move _7) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"_5 = <str as ToOwned>::to_owned(copy _6) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_236 = copy (_4.0: std::ptr::Unique<std::mem::MaybeUninit<[std::string::String; 1]>>) as *const std::mem::MaybeUninit<[std::string::String; 1]> (BoxDerefTransmute);"###, r###"_237 = copy _236 as *const () (PtrToPtr);"###, r###"_238 = copy _237 as usize (Transmute);"###, r###"_239 = Sub(const <std::mem::MaybeUninit<[std::string::String; 1]> as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_240 = BitAnd(copy _238, copy _239);"###, r###"_241 = Eq(copy _240, const 0_usize);"###], r###"assert(copy _241, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <std::mem::MaybeUninit<[std::string::String; 1]> as std::mem::SizedTypeProperties>::ALIGN, copy _238) -> [success: bb118, unwind unreachable];"###⟩,
    ⟨[r###"_8 = &((*_1).5: std::option::Option<regexrel::Witness>);"###, r###"_9 = discriminant((*_8));"###], r###"switchInt(move _9) -> [1: bb5, 0: bb45, otherwise: bb8];"###⟩,
    ⟨[r###"_10 = &(((*_8) as Some).0: regexrel::Witness);"###, r###"_13 = &((*_10).0: std::string::String);"###], r###"_12 = serde_json::to_string::<std::string::String>(copy _13) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"_11 = Result::<std::string::String, serde_json::Error>::unwrap_or_else::<{closure@src/main.rs:737:66: 737:69}>(move _12, const ZeroSized: {closure@src/main.rs:737:66: 737:69}) -> [return: bb7, unwind unreachable];"###⟩,
    ⟨[r###"_15 = discriminant(((*_1).3: regexrel::Query));"###], r###"switchInt(move _15) -> [0: bb10, 1: bb13, 2: bb12, 3: bb11, 4: bb9, otherwise: bb8];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_74 = &_11;"###, r###"_73 = (move _74,);"###, r###"_211 = no_retag copy (_73.0: &std::string::String);"###], r###"_76 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _211) -> [return: bb40, unwind unreachable];"###⟩,
    ⟨[r###"_66 = &_11;"###, r###"_65 = (move _66,);"###, r###"_212 = no_retag copy (_65.0: &std::string::String);"###], r###"_68 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _212) -> [return: bb37, unwind unreachable];"###⟩,
    ⟨[r###"_33 = &((*_10).1: std::string::String);"###], r###"_32 = std::string::String::as_str(move _33) -> [return: bb20, unwind unreachable];"###⟩,
    ⟨[r###"_27 = &_11;"###, r###"_26 = (move _27,);"###, r###"_213 = no_retag copy (_26.0: &std::string::String);"###], r###"_29 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _213) -> [return: bb17, unwind unreachable];"###⟩,
    ⟨[r###"_19 = &_11;"###, r###"_18 = (move _19,);"###, r###"_214 = no_retag copy (_18.0: &std::string::String);"###], r###"_21 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _214) -> [return: bb14, unwind unreachable];"###⟩,
    ⟨[r###"_20 = [move _21];"###, r###"_22 = const b"\x12shortest witness: \xc0\x00";"###, r###"_23 = &_20;"###], r###"_17 = Arguments::<'_>::new::<21, 1>(move _22, copy _23) -> [return: bb15, unwind unreachable];"###⟩,
    ⟨[], r###"_16 = format(move _17) -> [return: bb16, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = must_use::<std::string::String>(move _16) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[r###"_28 = [move _29];"###, r###"_30 = const b"\x16witness in left only: \xc0\x00";"###, r###"_31 = &_28;"###], r###"_25 = Arguments::<'_>::new::<25, 1>(move _30, copy _31) -> [return: bb18, unwind unreachable];"###⟩,
    ⟨[], r###"_24 = format(move _25) -> [return: bb19, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = must_use::<std::string::String>(move _24) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[], r###"_35 = <str as PartialEq>::eq(copy _32, const "left_only") -> [return: bb26, unwind unreachable];"###⟩,
    ⟨[r###"_52 = copy _32;"###, r###"_56 = &_52;"###, r###"_57 = &_11;"###, r###"_55 = (move _56, move _57);"###, r###"_215 = no_retag copy (_55.0: &&str);"###], r###"_59 = core::fmt::rt::Argument::<'_>::new_display::<&str>(copy _215) -> [return: bb33, unwind unreachable];"###⟩,
    ⟨[r###"_39 = &_11;"###, r###"_38 = (move _39,);"###, r###"_216 = no_retag copy (_38.0: &std::string::String);"###], r###"_41 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _216) -> [return: bb27, unwind unreachable];"###⟩,
    ⟨[], r###"_34 = <str as PartialEq>::eq(copy _32, const "right_only") -> [return: bb25, unwind unreachable];"###⟩,
    ⟨[r###"_47 = &_11;"###, r###"_46 = (move _47,);"###, r###"_217 = no_retag copy (_46.0: &std::string::String);"###], r###"_49 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _217) -> [return: bb30, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _34) -> [0: bb21, otherwise: bb24];"###⟩,
    ⟨[], r###"switchInt(move _35) -> [0: bb23, otherwise: bb22];"###⟩,
    ⟨[r###"_40 = [move _41];"###, r###"_42 = const b"\x16witness in left only: \xc0\x00";"###, r###"_43 = &_40;"###], r###"_37 = Arguments::<'_>::new::<25, 1>(move _42, copy _43) -> [return: bb28, unwind unreachable];"###⟩,
    ⟨[], r###"_36 = format(move _37) -> [return: bb29, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = must_use::<std::string::String>(move _36) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[r###"_48 = [move _49];"###, r###"_50 = const b"\x17witness in right only: \xc0\x00";"###, r###"_51 = &_48;"###], r###"_45 = Arguments::<'_>::new::<26, 1>(move _50, copy _51) -> [return: bb31, unwind unreachable];"###⟩,
    ⟨[], r###"_44 = format(move _45) -> [return: bb32, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = must_use::<std::string::String>(move _44) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[r###"_218 = no_retag copy (_55.1: &std::string::String);"###], r###"_60 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _218) -> [return: bb34, unwind unreachable];"###⟩,
    ⟨[r###"_58 = [move _59, move _60];"###, r###"_61 = const b"\x18distinguishing witness (\xc0\x03): \xc0\x00";"###, r###"_62 = &_58;"###], r###"_54 = Arguments::<'_>::new::<32, 2>(move _61, copy _62) -> [return: bb35, unwind unreachable];"###⟩,
    ⟨[], r###"_53 = format(move _54) -> [return: bb36, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = must_use::<std::string::String>(move _53) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[r###"_67 = [move _68];"###, r###"_69 = const b"\x15witness in language: \xc0\x00";"###, r###"_70 = &_67;"###], r###"_64 = Arguments::<'_>::new::<24, 1>(move _69, copy _70) -> [return: bb38, unwind unreachable];"###⟩,
    ⟨[], r###"_63 = format(move _64) -> [return: bb39, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = must_use::<std::string::String>(move _63) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[r###"_75 = [move _76];"###, r###"_77 = const b"\x0fmatched input: \xc0\x00";"###, r###"_78 = &_75;"###], r###"_72 = Arguments::<'_>::new::<18, 1>(move _77, copy _78) -> [return: bb41, unwind unreachable];"###⟩,
    ⟨[], r###"_71 = format(move _72) -> [return: bb42, unwind unreachable];"###⟩,
    ⟨[], r###"_14 = must_use::<std::string::String>(move _71) -> [return: bb43, unwind unreachable];"###⟩,
    ⟨[r###"_80 = &mut _3;"###, r###"_81 = move _14;"###], r###"_79 = Vec::<std::string::String>::push(move _80, move _81) -> [return: bb44, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_11) -> [return: bb45, unwind unreachable];"###⟩,
    ⟨[r###"_84 = discriminant(((*_1).4: regexrel::Verdict));"###], r###"switchInt(move _84) -> [2: bb47, 3: bb47, otherwise: bb46];"###⟩,
    ⟨[r###"_83 = const false;"###], r###"goto -> bb48;"###⟩,
    ⟨[r###"_83 = const true;"###], r###"goto -> bb48;"###⟩,
    ⟨[], r###"switchInt(move _83) -> [0: bb50, otherwise: bb49];"###⟩,
    ⟨[r###"_82 = const true;"###], r###"goto -> bb54;"###⟩,
    ⟨[r###"_86 = &((*_1).3: regexrel::Query);"###, r###"_87 = const render_text::promoted[2];"###], r###"_85 = <Query as PartialEq>::eq(move _86, move _87) -> [return: bb51, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _85) -> [0: bb53, otherwise: bb52];"###⟩,
    ⟨[r###"_88 = &((*_1).4: regexrel::Verdict);"###, r###"_89 = const render_text::promoted[1];"###], r###"_82 = <Verdict as PartialEq>::eq(move _88, move _89) -> [return: bb54, unwind unreachable];"###⟩,
    ⟨[r###"_82 = const false;"###], r###"goto -> bb54;"###⟩,
    ⟨[r###"_90 = copy _82;"###], r###"switchInt(move _90) -> [0: bb79, otherwise: bb55];"###⟩,
    ⟨[r###"_92 = &mut _3;"###, r###"_97 = &(((*_1).6: regexrel::report::Diagnostic).1: std::string::String);"###, r###"_96 = (move _97,);"###, r###"_219 = no_retag copy (_96.0: &std::string::String);"###], r###"_99 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _219) -> [return: bb56, unwind unreachable];"###⟩,
    ⟨[r###"_98 = [move _99];"###, r###"_100 = const b"\x08reason: \xc0\x00";"###, r###"_101 = &_98;"###], r###"_95 = Arguments::<'_>::new::<11, 1>(move _100, copy _101) -> [return: bb57, unwind unreachable];"###⟩,
    ⟨[], r###"_94 = format(move _95) -> [return: bb58, unwind unreachable];"###⟩,
    ⟨[], r###"_93 = must_use::<std::string::String>(move _94) -> [return: bb59, unwind unreachable];"###⟩,
    ⟨[], r###"_91 = Vec::<std::string::String>::push(move _92, move _93) -> [return: bb60, unwind unreachable];"###⟩,
    ⟨[r###"_102 = &(((*_1).6: regexrel::report::Diagnostic).2: std::option::Option<std::string::String>);"###, r###"_103 = discriminant((*_102));"###], r###"switchInt(move _103) -> [1: bb61, 0: bb66, otherwise: bb8];"###⟩,
    ⟨[r###"_104 = &(((*_102) as Some).0: std::string::String);"###, r###"_106 = &mut _3;"###, r###"_111 = &_104;"###, r###"_110 = (move _111,);"###, r###"_220 = no_retag copy (_110.0: &&std::string::String);"###], r###"_113 = core::fmt::rt::Argument::<'_>::new_display::<&std::string::String>(copy _220) -> [return: bb62, unwind unreachable];"###⟩,
    ⟨[r###"_112 = [move _113];"###, r###"_114 = const b"\x07input: \xc0\x00";"###, r###"_115 = &_112;"###], r###"_109 = Arguments::<'_>::new::<10, 1>(move _114, copy _115) -> [return: bb63, unwind unreachable];"###⟩,
    ⟨[], r###"_108 = format(move _109) -> [return: bb64, unwind unreachable];"###⟩,
    ⟨[], r###"_107 = must_use::<std::string::String>(move _108) -> [return: bb65, unwind unreachable];"###⟩,
    ⟨[], r###"_105 = Vec::<std::string::String>::push(move _106, move _107) -> [return: bb66, unwind unreachable];"###⟩,
    ⟨[r###"_116 = &(((*_1).6: regexrel::report::Diagnostic).3: std::option::Option<regexrel::FrontendError>);"###, r###"_117 = discriminant((*_116));"###], r###"switchInt(move _117) -> [1: bb67, 0: bb79, otherwise: bb8];"###⟩,
    ⟨[r###"_118 = &(((*_116) as Some).0: regexrel::FrontendError);"###, r###"_120 = &mut _3;"###, r###"_125 = &((*_118).2: usize);"###, r###"_126 = &((*_118).3: usize);"###, r###"_124 = (move _125, move _126);"###, r###"_221 = no_retag copy (_124.0: &usize);"###], r###"_128 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _221) -> [return: bb68, unwind unreachable];"###⟩,
    ⟨[r###"_222 = no_retag copy (_124.1: &usize);"###], r###"_129 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _222) -> [return: bb69, unwind unreachable];"###⟩,
    ⟨[r###"_127 = [move _128, move _129];"###, r###"_130 = const b"\x10location: bytes \xc0\x02..\xc0\x00";"###, r###"_131 = &_127;"###], r###"_123 = Arguments::<'_>::new::<23, 2>(move _130, copy _131) -> [return: bb70, unwind unreachable];"###⟩,
    ⟨[], r###"_122 = format(move _123) -> [return: bb71, unwind unreachable];"###⟩,
    ⟨[], r###"_121 = must_use::<std::string::String>(move _122) -> [return: bb72, unwind unreachable];"###⟩,
    ⟨[], r###"_119 = Vec::<std::string::String>::push(move _120, move _121) -> [return: bb73, unwind unreachable];"###⟩,
    ⟨[r###"_132 = &((*_118).4: std::option::Option<std::string::String>);"###, r###"_133 = discriminant((*_132));"###], r###"switchInt(move _133) -> [1: bb74, 0: bb79, otherwise: bb8];"###⟩,
    ⟨[r###"_134 = &(((*_132) as Some).0: std::string::String);"###, r###"_136 = &mut _3;"###, r###"_141 = &_134;"###, r###"_140 = (move _141,);"###, r###"_223 = no_retag copy (_140.0: &&std::string::String);"###], r###"_143 = core::fmt::rt::Argument::<'_>::new_display::<&std::string::String>(copy _223) -> [return: bb75, unwind unreachable];"###⟩,
    ⟨[r###"_142 = [move _143];"###, r###"_144 = const b"\x06hint: \xc0\x00";"###, r###"_145 = &_142;"###], r###"_139 = Arguments::<'_>::new::<9, 1>(move _144, copy _145) -> [return: bb76, unwind unreachable];"###⟩,
    ⟨[], r###"_138 = format(move _139) -> [return: bb77, unwind unreachable];"###⟩,
    ⟨[], r###"_137 = must_use::<std::string::String>(move _138) -> [return: bb78, unwind unreachable];"###⟩,
    ⟨[], r###"_135 = Vec::<std::string::String>::push(move _136, move _137) -> [return: bb79, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(copy _2) -> [0: bb80, otherwise: bb82];"###⟩,
    ⟨[r###"_147 = &((*_1).4: regexrel::Verdict);"###, r###"_148 = const render_text::promoted[0];"###], r###"_146 = <Verdict as PartialEq>::eq(move _147, move _148) -> [return: bb81, unwind unreachable];"###⟩,
    ⟨[], r###"switchInt(move _146) -> [0: bb112, otherwise: bb82];"###⟩,
    ⟨[r###"_150 = &mut _3;"###, r###"_155 = &(((*_1).7: regexrel::report::Statistics).0: usize);"###, r###"_159 = copy (((*_1).7: regexrel::report::Statistics).1: std::option::Option<usize>);"###], r###"_158 = Option::<usize>::map::<std::string::String, {closure@src/main.rs:783:22: 783:29}>(move _159, const ZeroSized: {closure@src/main.rs:783:22: 783:29}) -> [return: bb83, unwind unreachable];"###⟩,
    ⟨[], r###"_157 = Option::<std::string::String>::unwrap_or_else::<{closure@src/main.rs:784:33: 784:35}>(move _158, const ZeroSized: {closure@src/main.rs:784:33: 784:35}) -> [return: bb84, unwind unreachable];"###⟩,
    ⟨[r###"_156 = &_157;"###, r###"_160 = &(((*_1).7: regexrel::report::Statistics).2: usize);"###, r###"_161 = &(((*_1).7: regexrel::report::Statistics).4: usize);"###, r###"_162 = &(((*_1).7: regexrel::report::Statistics).3: usize);"###, r###"_163 = &(((*_1).7: regexrel::report::Statistics).5: u64);"###, r###"_154 = (move _155, move _156, move _160, move _161, move _162, move _163);"###, r###"_224 = no_retag copy (_154.0: &usize);"###], r###"_165 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _224) -> [return: bb85, unwind unreachable];"###⟩,
    ⟨[r###"_225 = no_retag copy (_154.1: &std::string::String);"###], r###"_166 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _225) -> [return: bb86, unwind unreachable];"###⟩,
    ⟨[r###"_226 = no_retag copy (_154.2: &usize);"###], r###"_167 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _226) -> [return: bb87, unwind unreachable];"###⟩,
    ⟨[r###"_227 = no_retag copy (_154.3: &usize);"###], r###"_168 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _227) -> [return: bb88, unwind unreachable];"###⟩,
    ⟨[r###"_228 = no_retag copy (_154.4: &usize);"###], r###"_169 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _228) -> [return: bb89, unwind unreachable];"###⟩,
    ⟨[r###"_229 = no_retag copy (_154.5: &u64);"###], r###"_170 = core::fmt::rt::Argument::<'_>::new_display::<u64>(copy _229) -> [return: bb90, unwind unreachable];"###⟩,
    ⟨[r###"_164 = [move _165, move _166, move _167, move _168, move _169, move _170];"###, r###"_171 = const b"\rstates: left=\xc0\x08, right=\xc0\n, product=\xc0\x03 / \xc0\x0e; transitions=\xc0\n; timeout=\xc0\x03 ms\x00";"###, r###"_172 = &_164;"###], r###"_153 = Arguments::<'_>::new::<75, 6>(move _171, copy _172) -> [return: bb91, unwind unreachable];"###⟩,
    ⟨[], r###"_152 = format(move _153) -> [return: bb92, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_157) -> [return: bb93, unwind unreachable];"###⟩,
    ⟨[], r###"_151 = must_use::<std::string::String>(move _152) -> [return: bb94, unwind unreachable];"###⟩,
    ⟨[], r###"_149 = Vec::<std::string::String>::push(move _150, move _151) -> [return: bb95, unwind unreachable];"###⟩,
    ⟨[r###"_173 = &(((*_1).2: regexrel::BackendInfo).3: std::option::Option<regexrel::OrientationSelection>);"###, r###"_174 = discriminant((*_173));"###], r###"switchInt(move _174) -> [1: bb96, 0: bb110, otherwise: bb8];"###⟩,
    ⟨[r###"_175 = &(((*_173) as Some).0: regexrel::OrientationSelection);"###, r###"_179 = &((*_175).5: std::option::Option<regexrel::OrientationProbeStatistics>);"###], r###"_178 = Option::<OrientationProbeStatistics>::as_ref(move _179) -> [return: bb97, unwind unreachable];"###⟩,
    ⟨[], r###"_177 = Option::<&OrientationProbeStatistics>::map::<std::string::String, {closure@src/main.rs:794:22: 794:29}>(move _178, const ZeroSized: {closure@src/main.rs:794:22: 794:29}) -> [return: bb98, unwind unreachable];"###⟩,
    ⟨[], r###"_176 = Option::<std::string::String>::unwrap_or_else::<{closure@src/main.rs:800:33: 800:35}>(move _177, const ZeroSized: {closure@src/main.rs:800:33: 800:35}) -> [return: bb99, unwind unreachable];"###⟩,
    ⟨[r###"_181 = &mut _3;"###, r###"_186 = &((*_175).1: std::string::String);"###, r###"_187 = &((*_175).2: std::string::String);"###, r###"_188 = &(((*_175).4: regexrel::OrientationProbeStatistics).10: u64);"###, r###"_189 = &(((*_175).4: regexrel::OrientationProbeStatistics).1: usize);"###, r###"_190 = &(((*_175).4: regexrel::OrientationProbeStatistics).2: usize);"###, r###"_191 = &_176;"###, r###"_185 = (move _186, move _187, move _188, move _189, move _190, move _191);"###, r###"_230 = no_retag copy (_185.0: &std::string::String);"###], r###"_193 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _230) -> [return: bb100, unwind unreachable];"###⟩,
    ⟨[r###"_231 = no_retag copy (_185.1: &std::string::String);"###], r###"_194 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _231) -> [return: bb101, unwind unreachable];"###⟩,
    ⟨[r###"_232 = no_retag copy (_185.2: &u64);"###], r###"_195 = core::fmt::rt::Argument::<'_>::new_display::<u64>(copy _232) -> [return: bb102, unwind unreachable];"###⟩,
    ⟨[r###"_233 = no_retag copy (_185.3: &usize);"###], r###"_196 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _233) -> [return: bb103, unwind unreachable];"###⟩,
    ⟨[r###"_234 = no_retag copy (_185.4: &usize);"###], r###"_197 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _234) -> [return: bb104, unwind unreachable];"###⟩,
    ⟨[r###"_235 = no_retag copy (_185.5: &std::string::String);"###], r###"_198 = core::fmt::rt::Argument::<'_>::new_display::<std::string::String>(copy _235) -> [return: bb105, unwind unreachable];"###⟩,
    ⟨[r###"_192 = [move _193, move _194, move _195, move _196, move _197, move _198];"###, r###"_199 = const b"\x16orientation: selected=\xc0\t, reason=\xc0\x0f; forward(cost=\xc0\t, states=\xc0\x0e, transitions=\xc0\x03); \xc0\x00";"###, r###"_200 = &_192;"###], r###"_184 = Arguments::<'_>::new::<85, 6>(move _199, copy _200) -> [return: bb106, unwind unreachable];"###⟩,
    ⟨[], r###"_183 = format(move _184) -> [return: bb107, unwind unreachable];"###⟩,
    ⟨[], r###"_182 = must_use::<std::string::String>(move _183) -> [return: bb108, unwind unreachable];"###⟩,
    ⟨[], r###"_180 = Vec::<std::string::String>::push(move _181, move _182) -> [return: bb109, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_176) -> [return: bb110, unwind unreachable];"###⟩,
    ⟨[r###"_202 = &mut _3;"###, r###"_204 = const TIMING_PLACEHOLDER;"###], r###"_203 = <str as ToOwned>::to_owned(move _204) -> [return: bb111, unwind unreachable];"###⟩,
    ⟨[], r###"_201 = Vec::<std::string::String>::push(move _202, move _203) -> [return: bb112, unwind unreachable];"###⟩,
    ⟨[r###"_206 = &mut _3;"###], r###"_207 = std::string::String::new() -> [return: bb113, unwind unreachable];"###⟩,
    ⟨[], r###"_205 = Vec::<std::string::String>::push(move _206, move _207) -> [return: bb114, unwind unreachable];"###⟩,
    ⟨[r###"_209 = &_3;"###], r###"_208 = <Vec<std::string::String> as Deref>::deref(move _209) -> [return: bb115, unwind unreachable];"###⟩,
    ⟨[r###"_210 = const "\n";"###], r###"_0 = std::slice::<impl [std::string::String]>::join::<&str>(copy _208, move _210) -> [return: bb116, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_3) -> [return: bb117, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩,
    ⟨[r###"_242 = copy _236 as *const () (PtrToPtr);"###, r###"_243 = copy _242 as usize (Transmute);"###, r###"_244 = Ne(const <std::mem::MaybeUninit<[std::string::String; 1]> as std::mem::SizedTypeProperties>::SIZE, const 0_usize);"###, r###"_245 = Eq(copy _243, const 0_usize);"###, r###"_246 = BitAnd(copy _245, copy _244);"###, r###"_247 = Not(copy _246);"###], r###"assert(copy _247, "null pointer dereference occurred") -> [success: bb119, unwind unreachable];"###⟩,
    ⟨[r###"(((*_236).1: std::mem::ManuallyDrop<[std::string::String; 1]>).0: [std::string::String; 1]) = [move _5];"###], r###"_3 = std::boxed::box_assume_init_into_vec_unsafe::<std::string::String, 1>(copy _4) -> [return: bb4, unwind unreachable];"###⟩]⟩

def cli20610 : Body :=
  ⟨20610, 20614, 20619, r###"const render_text::promoted[0]: &Verdict = {"###, 1, [
    ⟨[r###"_1 = regexrel::Verdict::Unknown;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli20621 : Body :=
  ⟨20621, 20625, 20630, r###"const render_text::promoted[1]: &Verdict = {"###, 1, [
    ⟨[r###"_1 = No;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli20632 : Body :=
  ⟨20632, 20636, 20641, r###"const render_text::promoted[2]: &Query = {"###, 1, [
    ⟨[r###"_1 = regexrel::Query::Match;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli20643 : Body :=
  ⟨20643, 20647, 20659, r###"fn render_text::{closure#0}(_1: {closure@src/main.rs:737:66: 737:69}, _2: serde_json::Error) -> std::string::String {"###, 1, [
    ⟨[r###"_3 = const "<invalid>";"###], r###"_0 = <str as ToOwned>::to_owned(move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"drop(_2) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli20665 : Body :=
  ⟨20665, 20670, 20678, r###"fn render_text::{closure#3}(_1: {closure@src/main.rs:783:22: 783:29}, _2: usize) -> std::string::String {"###, 1, [
    ⟨[r###"_3 = &_2;"###], r###"_0 = <usize as ToString>::to_string(move _3) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli20680 : Body :=
  ⟨20680, 20684, 20692, r###"fn render_text::{closure#4}(_1: {closure@src/main.rs:784:33: 784:35}) -> std::string::String {"###, 1, [
    ⟨[r###"_2 = const "-";"###], r###"_0 = <str as ToOwned>::to_owned(move _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli20698 : Body :=
  ⟨20698, 20723, 20760, r###"fn render_text::{closure#1}(_1: {closure@src/main.rs:794:22: 794:29}, _2: &OrientationProbeStatistics) -> std::string::String {"###, 1, [
    ⟨[r###"_6 = &((*_2).10: u64);"###, r###"_7 = &((*_2).1: usize);"###, r###"_8 = &((*_2).2: usize);"###, r###"_5 = (move _6, move _7, move _8);"###, r###"_15 = no_retag copy (_5.0: &u64);"###], r###"_10 = core::fmt::rt::Argument::<'_>::new_display::<u64>(copy _15) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[r###"_16 = no_retag copy (_5.1: &usize);"###], r###"_11 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _16) -> [return: bb2, unwind unreachable];"###⟩,
    ⟨[r###"_17 = no_retag copy (_5.2: &usize);"###], r###"_12 = core::fmt::rt::Argument::<'_>::new_display::<usize>(copy _17) -> [return: bb3, unwind unreachable];"###⟩,
    ⟨[r###"_9 = [move _10, move _11, move _12];"###, r###"_13 = const b"\x0ereversed(cost=\xc0\t, states=\xc0\x0e, transitions=\xc0\x01)\x00";"###, r###"_14 = &_9;"###], r###"_4 = Arguments::<'_>::new::<46, 3>(move _13, copy _14) -> [return: bb4, unwind unreachable];"###⟩,
    ⟨[], r###"_3 = format(move _4) -> [return: bb5, unwind unreachable];"###⟩,
    ⟨[], r###"_0 = must_use::<std::string::String>(move _3) -> [return: bb6, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli20768 : Body :=
  ⟨20768, 20772, 20780, r###"fn render_text::{closure#2}(_1: {closure@src/main.rs:800:33: 800:35}) -> std::string::String {"###, 1, [
    ⟨[r###"_2 = const "reversed(not-run)";"###], r###"_0 = <str as ToOwned>::to_owned(move _2) -> [return: bb1, unwind unreachable];"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli20787 : Body :=
  ⟨20787, 20800, 20844, r###"fn policy_fails(_1: FailOn, _2: Verdict) -> bool {"###, 1, [
    ⟨[r###"_3 = discriminant(_1);"###], r###"switchInt(move _3) -> [0: bb5, 1: bb4, 2: bb3, 3: bb2, otherwise: bb1];"###⟩,
    ⟨[], r###"unreachable;"###⟩,
    ⟨[r###"_7 = &_2;"###, r###"_8 = const policy_fails::promoted[0];"###], r###"_0 = <Verdict as PartialEq>::ne(move _7, move _8) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_6 = discriminant(_2);"###], r###"switchInt(move _6) -> [2: bb7, 3: bb7, otherwise: bb6];"###⟩,
    ⟨[r###"_4 = &_2;"###, r###"_5 = const policy_fails::promoted[1];"###], r###"_0 = <Verdict as PartialEq>::eq(move _4, move _5) -> [return: bb8, unwind unreachable];"###⟩,
    ⟨[r###"_0 = const false;"###], r###"goto -> bb8;"###⟩,
    ⟨[r###"_0 = const false;"###], r###"goto -> bb8;"###⟩,
    ⟨[r###"_0 = const true;"###], r###"goto -> bb8;"###⟩,
    ⟨[], r###"return;"###⟩]⟩

def cli20846 : Body :=
  ⟨20846, 20850, 20855, r###"const policy_fails::promoted[0]: &Verdict = {"###, 1, [
    ⟨[r###"_1 = Yes;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cli20857 : Body :=
  ⟨20857, 20861, 20866, r###"const policy_fails::promoted[1]: &Verdict = {"###, 1, [
    ⟨[r###"_1 = No;"###, r###"_0 = &_1;"###], r###"return;"###⟩]⟩

def cliBodies : List Body := [
  cli274,
  cli322,
  cli346,
  cli933,
  cli954,
  cli975,
  cli996,
  cli1017,
  cli1038,
  cli1059,
  cli1081,
  cli2310,
  cli2328,
  cli4541,
  cli4552,
  cli4563,
  cli4574,
  cli4585,
  cli4596,
  cli4607,
  cli4618,
  cli7029,
  cli7091,
  cli7100,
  cli7111,
  cli7128,
  cli7264,
  cli7380,
  cli7389,
  cli7400,
  cli7429,
  cli7778,
  cli7867,
  cli7876,
  cli7887,
  cli7910,
  cli8080,
  cli8133,
  cli8144,
  cli8159,
  cli8206,
  cli8283,
  cli8294,
  cli8311,
  cli8435,
  cli8506,
  cli8530,
  cli8541,
  cli8560,
  cli8846,
  cli8870,
  cli9722,
  cli9737,
  cli9752,
  cli9767,
  cli9782,
  cli9797,
  cli9812,
  cli9827,
  cli9848,
  cli9869,
  cli9890,
  cli9911,
  cli9932,
  cli9953,
  cli9974,
  cli9995,
  cli10016,
  cli10037,
  cli11606,
  cli13096,
  cli13107,
  cli13118,
  cli13129,
  cli13140,
  cli13151,
  cli13162,
  cli13173,
  cli13184,
  cli13195,
  cli13206,
  cli14907,
  cli15047,
  cli15062,
  cli15077,
  cli15092,
  cli15107,
  cli15122,
  cli15137,
  cli15152,
  cli15191,
  cli15547,
  cli15558,
  cli15624,
  cli15689,
  cli15988,
  cli16003,
  cli16048,
  cli16070,
  cli18819,
  cli19058,
  cli19536,
  cli20610,
  cli20621,
  cli20632,
  cli20643,
  cli20665,
  cli20680,
  cli20698,
  cli20768,
  cli20787,
  cli20846,
  cli20857]


end RegexRel.SourceMatch.ProcessPin
