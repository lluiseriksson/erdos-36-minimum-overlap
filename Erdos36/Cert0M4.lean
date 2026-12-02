import Erdos36.Cert0Data

namespace Erdos36

def cert0M4a_nodes : List Int := [
    -4427, -4409, -4390, -4371, -4352, -4335, -4320, -4307, -4297, -4290, -4286, -4282, -4276, -4267, -4254, -4236,
    -4213, -4184, -4149, -4111, -4080, -4062, -4056, -4054, -4047, -4027, -3985, -3906, -3754, -3436, -2743
  ]
def cert0M4a_tags : List Nat := [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0,
    2, 2, 0, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0M4a_ok :
    checkSegM cert0 (-4427) (-2743) cert0M4a_nodes cert0M4a_tags (73579298621823) = true := by decide

def cert0M4b_nodes : List Int := [
    -2743, -1381, -510, -184, -80, -59, -58, -57, -45, 21, 46, 48, 49, 69, 169, 486,
    1342, 2732, 3439, 3766, 3931, 4031, 4106, 4173, 4238, 4301, 4360, 4413, 4460, 4501, 4537, 4569
  ]
def cert0M4b_tags : List Nat := [
    1, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0M4b_ok :
    checkSegM cert0 (-2743) (4569) cert0M4b_nodes cert0M4b_tags (1052277230316097) = true := by decide

end Erdos36
