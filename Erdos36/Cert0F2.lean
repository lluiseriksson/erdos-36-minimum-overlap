import Erdos36.Cert0Data

namespace Erdos36

def cert0F2_nodes : List Int := [
    -1479, -1439, -1398, -1357, -1316, -1275, -1234, -1194, -1154, -1115, -1077, -1039, -1001, -963, -925, -887,
    -849, -811, -773, -733, -694, -656, -619, -582, -546, -507, -462, -409, -347, -276, -200, -130
  ]
def cert0F2_tags : List Nat := [
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0F2_ok :
    checkSegF cert0 (-1479) (-130) cert0F2_nodes cert0F2_tags (481779541) = true := by decide

end Erdos36
