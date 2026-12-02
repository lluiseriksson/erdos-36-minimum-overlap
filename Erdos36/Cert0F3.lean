import Erdos36.Cert0Data

namespace Erdos36

def cert0F3_nodes : List Int := [
    -130, -71, -23, 15, 49, 84, 130, 187, 252, 315, 371, 417, 454, 490, 526, 565,
    610, 660, 713, 767, 819, 869, 916, 960, 1002, 1042, 1081, 1119, 1157, 1195, 1233, 1272
  ]
def cert0F3_tags : List Nat := [
    2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0F3_ok :
    checkSegF cert0 (-130) (1272) cert0F3_nodes cert0F3_tags (651805482) = true := by decide

end Erdos36
