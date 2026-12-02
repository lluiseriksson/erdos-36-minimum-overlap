import Erdos36.Cert0Data

namespace Erdos36

def cert0M3a_nodes : List Int := [
    -4884, -4878, -4872, -4865, -4858, -4850, -4842, -4833, -4824, -4814, -4804, -4794, -4784, -4774, -4764, -4754,
    -4744, -4734, -4724, -4715, -4706, -4698, -4690, -4683, -4676, -4669, -4663, -4657, -4652, -4647, -4642
  ]
def cert0M3a_tags : List Nat := [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0M3a_ok :
    checkSegM cert0 (-4884) (-4642) cert0M3a_nodes cert0M3a_tags (1808976025) = true := by decide

def cert0M3b_nodes : List Int := [
    -4642, -4637, -4632, -4627, -4622, -4617, -4612, -4607, -4602, -4597, -4592, -4587, -4582, -4577, -4572, -4567,
    -4562, -4557, -4552, -4547, -4542, -4536, -4529, -4522, -4514, -4505, -4495, -4484, -4472, -4458, -4443, -4427
  ]
def cert0M3b_tags : List Nat := [
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0M3b_ok :
    checkSegM cert0 (-4642) (-4427) cert0M3b_nodes cert0M3b_tags (1988551551) = true := by decide

end Erdos36
