import Erdos36.Cert0Data

namespace Erdos36

def cert0M5a_nodes : List Int := [
    4569, 4597, 4622, 4645, 4665, 4683, 4700, 4715, 4728, 4739, 4749, 4757, 4763, 4768, 4772, 4776,
    4781, 4787, 4794, 4803, 4813, 4825, 4838, 4853, 4870, 4888, 4908, 4929, 4951, 4974, 4998
  ]
def cert0M5a_tags : List Nat := [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2,
    2, 2, 2, 2, 2, 0, 0, 2, 0, 2, 0, 0, 0, 2
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0M5a_ok :
    checkSegM cert0 (4569) (4998) cert0M5a_nodes cert0M5a_tags (7878578926) = true := by decide

def cert0M5b_nodes : List Int := [
    4998, 5022, 5045, 5068, 5090, 5111, 5130, 5148, 5165, 5180, 5194, 5207, 5219, 5230, 5240, 5249,
    5258, 5266, 5273, 5280, 5287, 5293, 5299, 5305, 5311, 5316, 5321, 5326, 5331, 5336, 5341, 5346
  ]
def cert0M5b_tags : List Nat := [
    0, 0, 2, 2, 2, 0, 0, 2, 0, 0, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0M5b_ok :
    checkSegM cert0 (4998) (5346) cert0M5b_nodes cert0M5b_tags (181486152) = true := by decide

end Erdos36
