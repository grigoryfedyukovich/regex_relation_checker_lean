import RegexRel.OneReader.ValueTypedLayout

/-! Recover complete block spans from the independent control image, then
bind a candidate at the same addresses. A changed instruction never supplies
its own expectation. -/
namespace RegexRel.OneReader.ClosedImage
open LinkedBodies ValueMemory
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

structure Location where
  first : Nat
  entry : Nat
  stop : Nat
  blocks : Nat

def readCapture (a : Location) (img : Array String) : Option Capture := do
  guard (0 < a.first && a.first < a.entry && a.entry < a.stop && a.stop ≤ img.size)
  let signature ← img[a.first-1]?
  let mut chunks : Array (List String × String) := #[]
  let mut current : Array String := #[]
  for line in img.extract (a.entry-1) (a.stop-1) do
    if line == "    }" then
      let term ← current.back?
      chunks := chunks.push (current.pop.toList,term)
      current := #[]
    else if line.startsWith "        " then
      current := current.push (line.drop 8).toString
  guard (chunks.size == a.blocks)
  let cap : Capture := ⟨a.first,a.entry,signature,chunks.toList⟩
  guard (cap.check img)
  return cap

structure Body where
  loc : Location
  capture : Capture
  locals : LocalLayout
  code : List Code

def load (a : Location) (img : Array String) : Option Body := do
  let cap ← readCapture a img
  let layout ← captureLocalLayout cap img
  let code ← compileTyped layout.lookup cap.text
  return ⟨a,cap,layout,code⟩

def Body.accept (b : Body) (img : Array String) : Bool :=
  b.capture.check img && decide (captureLocalLayout b.capture img = some b.locals) &&
    typedAuditGate b.capture img b.code

theorem Body.accept_checked {b : Body} {img} (h : b.accept img = true) :
    b.capture.check img = true ∧ captureLocalLayout b.capture img = some b.locals ∧
      typedAuditGate b.capture img b.code = true := by
  simpa [accept,Bool.and_eq_true,and_assoc] using h

theorem Body.accept_run {b : Body} {img} (h : b.accept img = true)
    (w : World) (fuel pc : Nat) (s : Store) :
    (typedAudit b.capture img b.code w fuel pc s).map Prod.fst = run w b.code fuel pc s :=
  typedAudit_erased (accept_checked h).2.2 w fuel pc s

def pinLocations : List Location := [
  ⟨5391,5398,5439,9⟩, ⟨5613,5620,5626,1⟩, ⟨5910,5914,5918,1⟩, ⟨5920,5928,5942,3⟩,
  ⟨5999,6007,6020,3⟩, ⟨6022,6032,6056,5⟩, ⟨6058,6064,6073,2⟩, ⟨6112,6118,6126,2⟩,
  ⟨6128,6135,6144,2⟩, ⟨6485,6489,6493,1⟩, ⟨6499,6503,6507,1⟩, ⟨6509,6513,6517,1⟩,
  ⟨6557,6567,6574,2⟩, ⟨6576,6583,6590,2⟩, ⟨6592,6600,6607,2⟩, ⟨6609,6722,6976,50⟩,
  ⟨7015,7019,7023,1⟩, ⟨7030,7034,7038,1⟩, ⟨7044,7052,7059,2⟩, ⟨7093,7099,7106,2⟩,
  ⟨7247,7254,7263,2⟩, ⟨8599,8604,8612,2⟩, ⟨8614,8619,8627,2⟩, ⟨8629,8635,8662,6⟩,
  ⟨8672,8680,8701,5⟩, ⟨8703,8718,8770,11⟩, ⟨8897,8909,8934,6⟩, ⟨9021,9025,9030,1⟩,
  ⟨10687,10696,10705,2⟩, ⟨10707,10711,10716,1⟩, ⟨11135,11139,11144,1⟩, ⟨11146,11150,11155,1⟩,
  ⟨11157,11164,11173,2⟩, ⟨11175,11179,11184,1⟩, ⟨11410,11414,11419,1⟩, ⟨13240,13453,13899,90⟩,
  ⟨13901,14084,14475,78⟩, ⟨14477,14490,14506,3⟩, ⟨14508,14519,14588,15⟩, ⟨14590,14616,14669,11⟩,
  ⟨14671,14734,14870,27⟩, ⟨14879,14883,14888,1⟩, ⟨14890,14898,14907,2⟩, ⟨14909,14913,14918,1⟩,
  ⟨15145,15149,15154,1⟩, ⟨15156,15203,15298,17⟩, ⟨15354,15358,15363,1⟩, ⟨15365,15369,15376,2⟩,
  ⟨15378,15446,15597,28⟩, ⟨15706,15745,15820,13⟩, ⟨15872,15922,16007,17⟩, ⟨16017,16061,16139,15⟩,
  ⟨16448,16455,16464,2⟩, ⟨16474,16543,16668,25⟩, ⟨16676,16720,16819,20⟩, ⟨27974,27979,27983,1⟩,
  ⟨27985,27996,28012,3⟩, ⟨28317,28322,28326,1⟩, ⟨28851,28857,28861,1⟩, ⟨29140,29147,29160,3⟩,
  ⟨29194,29200,29209,2⟩, ⟨29407,29411,29419,2⟩, ⟨29421,29444,29482,6⟩, ⟨29484,29506,29548,7⟩,
  ⟨29550,29594,29688,19⟩, ⟨29690,29696,29702,1⟩, ⟨29704,29707,29714,2⟩, ⟨29716,29745,29805,10⟩,
  ⟨29807,29830,29878,8⟩, ⟨29880,29895,29934,9⟩, ⟨29936,29941,29949,2⟩, ⟨29951,29974,30016,8⟩,
  ⟨30018,30026,30033,1⟩, ⟨30035,30123,30291,29⟩, ⟨30293,30354,30458,19⟩, ⟨30460,30531,30661,23⟩,
  ⟨30663,30675,30699,6⟩, ⟨30701,30710,30734,6⟩, ⟨30736,30756,30803,10⟩, ⟨30805,30810,30818,2⟩,
  ⟨31508,31568,31685,22⟩, ⟨31687,31696,31720,6⟩, ⟨31722,31731,31745,3⟩, ⟨31747,31755,31768,3⟩,
  ⟨32513,32517,32521,1⟩, ⟨32523,32530,32556,6⟩, ⟨33053,33060,33066,1⟩, ⟨33110,33115,33137,5⟩,
  ⟨33210,33226,33245,2⟩, ⟨51103,51108,51120,3⟩, ⟨51253,51270,51287,3⟩, ⟨51490,51496,51505,2⟩,
  ⟨51507,51564,51673,22⟩, ⟨51675,51688,51722,8⟩, ⟨51730,51742,51762,3⟩, ⟨51764,51771,51783,3⟩,
  ⟨51785,51797,51820,5⟩, ⟨51822,51826,51830,1⟩, ⟨51832,51861,51937,17⟩, ⟨51939,52009,52156,30⟩,
  ⟨52158,52167,52176,2⟩, ⟨52178,52189,52206,4⟩, ⟨52208,52218,52231,3⟩, ⟨52233,52249,52284,7⟩,
  ⟨52286,52299,52315,4⟩, ⟨52317,52449,52659,41⟩, ⟨52661,52751,52920,33⟩, ⟨52975,52982,52988,1⟩,
  ⟨53573,53583,53594,2⟩, ⟨53596,53602,53610,2⟩, ⟨53612,53618,53626,2⟩, ⟨53628,53635,53649,3⟩,
  ⟨53651,53660,53688,6⟩, ⟨53732,53807,53929,25⟩, ⟨53936,53943,53955,3⟩, ⟨53957,53965,53982,4⟩,
  ⟨53984,53995,54018,5⟩, ⟨54020,54031,54058,6⟩, ⟨54060,54068,54088,5⟩, ⟨54090,54096,54100,1⟩,
  ⟨54102,54188,54395,42⟩, ⟨54401,54405,54409,1⟩, ⟨54411,54473,54641,36⟩, ⟨54647,54651,54655,1⟩,
  ⟨54657,54805,55124,62⟩, ⟨55151,55368,55770,78⟩, ⟨55812,55823,55845,5⟩, ⟨55859,55869,55887,4⟩,
  ⟨55894,55954,56045,17⟩, ⟨56047,56055,56065,2⟩, ⟨56067,56084,56115,6⟩, ⟨56131,56278,56626,72⟩,
  ⟨56668,56677,56698,5⟩, ⟨56705,56797,57105,65⟩, ⟨57145,57152,57157,1⟩, ⟨57159,57191,57256,13⟩,
  ⟨57271,57275,57280,1⟩, ⟨57282,57449,57833,77⟩, ⟨57855,57950,58118,34⟩, ⟨58128,58138,58156,4⟩,
  ⟨58163,58170,58179,2⟩, ⟨58181,58233,58358,26⟩, ⟨58374,58430,58538,20⟩, ⟨64098,64105,64111,1⟩,
  ⟨64521,64534,64555,5⟩, ⟨65289,65299,65331,8⟩, ⟨65743,65762,65801,6⟩, ⟨66940,66966,66995,2⟩,
  ⟨67787,67803,67831,5⟩, ⟨73643,73675,73749,16⟩, ⟨73830,74028,74356,62⟩, ⟨74374,74495,74680,35⟩,
  ⟨75947,76069,76254,35⟩, ⟨76436,76456,76499,9⟩, ⟨76501,76542,76608,11⟩, ⟨76630,76732,76892,29⟩,
  ⟨78099,78104,78131,6⟩, ⟨78330,78335,78342,2⟩, ⟨78344,78492,78756,49⟩, ⟨78758,78765,78774,2⟩,
  ⟨78776,78780,78787,2⟩, ⟨78789,78851,78948,19⟩, ⟨79011,79032,79069,9⟩, ⟨79298,79363,79545,36⟩,
  ⟨79556,79559,79564,1⟩]

def cliLocations : List Location := [
  ⟨7230,7235,7262,6⟩, ⟨17871,17875,17880,1⟩, ⟨18819,18904,19045,27⟩, ⟨26049,26440,27151,137⟩]

def imageGate (locations : List Location) (control candidate : Array String) : Bool :=
  locations.all fun loc =>
    match load loc control with
    | none => false
    | some b => b.accept candidate

theorem checked {ls control candidate} (g : imageGate ls control candidate = true)
    {a : Location} (mem : a ∈ ls) :
    ∃ b, load a control = some b ∧ b.capture.check candidate = true ∧
      captureLocalLayout b.capture candidate = some b.locals ∧ typedAuditGate b.capture candidate b.code = true := by
  have ok := List.all_eq_true.mp g a mem
  cases h : load a control with
  | none => simp [h] at ok
  | some b => exact ⟨b,rfl,Body.accept_checked (by simpa [h] using ok)⟩

theorem refuses {ls control candidate a b} (mem : a ∈ ls)
    (got : load a control = some b) (denied : b.accept candidate = false) :
    imageGate ls control candidate = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have ok := List.all_eq_true.mp h a mem
  simp [got,denied] at ok

def checkedPair (pin cli pin' cli' : Array String) :=
  imageGate pinLocations pin pin' && imageGate cliLocations cli cli'

theorem dimensions : pinLocations.length = 165 ∧ cliLocations.length = 4 ∧
    (pinLocations.map Location.first).Nodup ∧ (cliLocations.map Location.first).Nodup := by decide

end RegexRel.OneReader.ClosedImage
