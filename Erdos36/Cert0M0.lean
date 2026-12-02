import Erdos36.Cert0Data

namespace Erdos36

def cert0M0a_nodes : List Int := [
    -8192, -7402, -7090, -6952, -6884, -6849, -6834, -6829, -6827, -6820, -6802, -6773, -6743, -6719, -6702, -6692,
    -6687, -6683, -6676, -6664, -6645, -6620, -6590, -6557, -6527, -6500, -6477, -6458, -6443, -6432, -6424
  ]
def cert0M0a_tags : List Nat := [
    2, 2, 0, 0, 0, 0, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1,
    2, 2, 0, 2, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0M0a_ok :
    checkSegM cert0 (-8192) (-6424) cert0M0a_nodes cert0M0a_tags (8940842994) = true := by decide

def cert0M0b_nodes : List Int := [
    -6424, -6418, -6413, -6409, -6403, -6395, -6385, -6373, -6359, -6344, -6330, -6317, -6306, -6297, -6290, -6286,
    -6282, -6277, -6270, -6260, -6247, -6230, -6209, -6183, -6152, -6117, -6078, -6037, -5996, -5958, -5923, -5892
  ]
def cert0M0b_tags : List Nat := [
    2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2,
    2, 2, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0M0b_ok :
    checkSegM cert0 (-6424) (-5892) cert0M0b_nodes cert0M0b_tags (1878425976) = true := by decide

end Erdos36
