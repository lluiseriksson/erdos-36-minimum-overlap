import Erdos36.Cert0Data

namespace Erdos36

def cert0F5_nodes : List Int := [
    2525, 2564, 2604, 2646, 2689, 2734, 2781, 2829, 2878, 2927, 2976, 3024, 3072, 3121, 3171, 3224,
    3280, 3340, 3402, 3460, 3510, 3550, 3584, 3617, 3666, 3733, 3816, 3889, 3931, 3962, 4017, 4096
  ]
def cert0F5_tags : List Nat := [
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0F5_ok :
    checkSegF cert0 (2525) (4096) cert0F5_nodes cert0F5_tags (757204665) = true := by decide

end Erdos36
