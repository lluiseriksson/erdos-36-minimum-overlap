import Erdos36.Cert0Data

namespace Erdos36

def cert0M2a_nodes : List Int := [
    -5418, -5409, -5399, -5388, -5376, -5363, -5349, -5335, -5320, -5304, -5287, -5270, -5253, -5236, -5219, -5203,
    -5187, -5172, -5158, -5145, -5133, -5121, -5110, -5100, -5091, -5083, -5076, -5070, -5064, -5059, -5054
  ]
def cert0M2a_tags : List Nat := [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0M2a_ok :
    checkSegM cert0 (-5418) (-5054) cert0M2a_nodes cert0M2a_tags (6557582152) = true := by decide

def cert0M2b_nodes : List Int := [
    -5054, -5049, -5044, -5039, -5034, -5029, -5024, -5019, -5013, -5007, -5001, -4995, -4989, -4982, -4975, -4969,
    -4963, -4957, -4951, -4945, -4939, -4934, -4929, -4924, -4919, -4914, -4909, -4904, -4899, -4894, -4889, -4884
  ]
def cert0M2b_tags : List Nat := [
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0M2b_ok :
    checkSegM cert0 (-5054) (-4884) cert0M2b_nodes cert0M2b_tags (374064057) = true := by decide

end Erdos36
