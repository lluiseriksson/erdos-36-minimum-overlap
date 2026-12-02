import Erdos36.Cert0Data

namespace Erdos36

def cert0F4_nodes : List Int := [
    1272, 1311, 1350, 1389, 1428, 1467, 1506, 1544, 1582, 1620, 1658, 1696, 1735, 1775, 1816, 1858,
    1901, 1945, 1989, 2034, 2078, 2122, 2165, 2207, 2249, 2290, 2330, 2369, 2408, 2447, 2486, 2525
  ]
def cert0F4_tags : List Nat := [
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0F4_ok :
    checkSegF cert0 (1272) (2525) cert0F4_nodes cert0F4_tags (457877296) = true := by decide

end Erdos36
