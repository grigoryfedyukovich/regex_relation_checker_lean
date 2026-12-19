module

public import RegexRel.MatchRelD1MirInitDecode

@[expose] public section
namespace RegexRel.MatchRelD1MirInit

/-- brzozowskiNew MIR SHA-256 `4c22ebbb3bf65131befca41fcf41f0d4274a38ecc8f3ab6b4d99f54bcdea0fd9`.
antimirovNew MIR SHA-256 `41b89eff04ec33aac905c87f95fb058ae30e3c85e5222307da3a7aa9d4b87f1a`.
empty MIR SHA-256 `d7ea5a8fa71ceaa04ebd15f764dab1b73373030bfa4eb1ce9c6a682d6bd45764`.
singleton MIR SHA-256 `70b9c27b1a0ed1e1dc8f21b5d0642da050a392a8c2d1ce5c2eb6e9eed1238d51`.
isEmpty MIR SHA-256 `27def7788d050accb1fdeabd02e7e8b1800bd171db5243db2849bf2371e4f864`.
nullable MIR SHA-256 `54253b626b04458d8acf7d9686e003ac0a3d4a6ed2bd9f1c7a97478e32d2e884`. -/
def capturedInit : Image := ⟨0,0,0,false⟩

theorem captured_initial_operands :
    capturedInit.brzozowskiId = 0 ∧ capturedInit.antimirovId = 0 ∧
      capturedInit.emptyKind = 0 ∧ capturedInit.requireAll = false := ⟨rfl,rfl,rfl,rfl⟩

end RegexRel.MatchRelD1MirInit
