import Erdos36.Cert0Data

namespace Erdos36

def cert0M6a_nodes : List Int := [
    5346, 5351, 5356, 5361, 5366, 5371, 5376, 5381, 5386, 5391, 5396, 5401, 5406, 5411, 5416, 5421,
    5426, 5431, 5436, 5441, 5446, 5451, 5456, 5461, 5466, 5471, 5476, 5481, 5486, 5492, 5498
  ]
def cert0M6a_tags : List Nat := [
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0M6a_ok :
    checkSegM cert0 (5346) (5498) cert0M6a_nodes cert0M6a_tags (407764745) = true := by decide

def cert0M6b_nodes : List Int := [
    5498, 5505, 5512, 5520, 5529, 5539, 5550, 5562, 5575, 5589, 5604, 5620, 5638, 5657, 5677, 5698,
    5719, 5740, 5760, 5779, 5796, 5811, 5823, 5833, 5840, 5845, 5849, 5854, 5860, 5869, 5880, 5894
  ]
def cert0M6b_tags : List Nat := [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 0
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0M6b_ok :
    checkSegM cert0 (5498) (5894) cert0M6b_nodes cert0M6b_tags (8847553964) = true := by decide

end Erdos36
