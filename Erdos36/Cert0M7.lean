import Erdos36.Cert0Data

namespace Erdos36

def cert0M7a_nodes : List Int := [
    5894, 5911, 5932, 5956, 5983, 6013, 6044, 6075, 6105, 6132, 6155, 6174, 6190, 6202, 6210, 6216,
    6220, 6225, 6233, 6244, 6259, 6277, 6298, 6321, 6345, 6367, 6386, 6402, 6414, 6422, 6427
  ]
def cert0M7a_tags : List Nat := [
    0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 2, 2, 0, 2, 2,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0M7a_ok :
    checkSegM cert0 (5894) (6427) cert0M7a_nodes cert0M7a_tags (7132877161) = true := by decide

def cert0M7b_nodes : List Int := [
    6427, 6431, 6437, 6446, 6459, 6477, 6501, 6530, 6564, 6602, 6638, 6669, 6694, 6714, 6729, 6740,
    6748, 6754, 6759, 6764, 6769, 6774, 6780, 6788, 6800, 6819, 6850, 6903, 7000, 7200, 7677, 8192
  ]
def cert0M7b_tags : List Nat := [
    2, 2, 2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 0, 2, 2, 0
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0M7b_ok :
    checkSegM cert0 (6427) (8192) cert0M7b_nodes cert0M7b_tags (153155868) = true := by decide

end Erdos36
