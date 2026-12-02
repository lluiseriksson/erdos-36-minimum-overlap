import Erdos36.Cert0Data

namespace Erdos36

def cert0F1_nodes : List Int := [
    -2670, -2632, -2594, -2556, -2517, -2478, -2439, -2400, -2362, -2324, -2286, -2248, -2210, -2172, -2134, -2095,
    -2056, -2017, -1978, -1939, -1900, -1861, -1822, -1784, -1746, -1708, -1670, -1632, -1594, -1556, -1518, -1479
  ]
def cert0F1_tags : List Nat := [
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0F1_ok :
    checkSegF cert0 (-2670) (-1479) cert0F1_nodes cert0F1_tags (572328181) = true := by decide

end Erdos36
