module

public import RegexRel.MatchRelD1MirKeysDecode

@[expose] public section
namespace RegexRel.MatchRelD1MirKeys

/-- reg_eq MIR SHA-256 `f4981d426e2e23832014eb6ec7ab66e8f4b6c5c8ec6fb767b577a3036c2bbbe4`.
kind_eq MIR SHA-256 `2ee1ddbb7b88df05dd2e12de581b0e9c392712f507d13f2788ef4470f3a6cfeb`.
reg_hash MIR SHA-256 `8d820554d8005a780fda877af3b568206a0b864f304a1660822f34125596dc59`.
kind_hash MIR SHA-256 `ee59219eeeaa916d7e82cc5909caa4d09994a11711f740b895c8199cdf09ff8d`.
compute MIR SHA-256 `88d66baf22750b4038ab6719131631b100cbffe8e6d163fef5236331761609d2`.
clone MIR SHA-256 `61d1e62ed5863b112e2f56cdad758169d9bb6c38f9715d5aebeb6a2686031a90`.
form_eq MIR SHA-256 `f23437f91dc2b17dc7a968640b9241f0c140b6de4f9280092f16b978edbae254`.
form_hash MIR SHA-256 `0813f9c1739723537308138e77f2d0b6d38652fe6bcd5035938344042325c485`. -/
def capturedKeys : Image := ⟨true,false,true,false,true⟩

theorem captured_key_guards :
    [capturedKeys.compareOnHash,capturedKeys.hashMismatch,capturedKeys.compareOnTag,
      capturedKeys.tagMismatch,capturedKeys.leafEquality] = [true,false,true,false,true] := rfl

end RegexRel.MatchRelD1MirKeys
