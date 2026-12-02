import Erdos36.Cert0Data

namespace Erdos36

def cert0F0_nodes : List Int := [
    -4096, -4003, -3962, -3931, -3875, -3790, -3706, -3639, -3587, -3547, -3512, -3477, -3437, -3390, -3340, -3293,
    -3250, -3211, -3173, -3135, -3097, -3058, -3019, -2980, -2941, -2902, -2863, -2824, -2785, -2746, -2708, -2670
  ]
def cert0F0_tags : List Nat := [
    1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0F0_ok :
    checkSegF cert0 (-4096) (-2670) cert0F0_nodes cert0F0_tags (1022304122) = true := by decide

end Erdos36
