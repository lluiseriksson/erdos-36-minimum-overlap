import Erdos36.Cert0Data

namespace Erdos36

def cert0M1a_nodes : List Int := [
    -5892, -5864, -5840, -5819, -5801, -5785, -5771, -5759, -5748, -5738, -5729, -5721, -5714, -5708, -5702, -5696,
    -5691, -5686, -5681, -5676, -5671, -5666, -5661, -5656, -5651, -5646, -5641, -5636, -5631, -5626, -5621
  ]
def cert0M1a_tags : List Nat := [
    0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0M1a_ok :
    checkSegM cert0 (-5892) (-5621) cert0M1a_nodes cert0M1a_tags (234479708) = true := by decide

def cert0M1b_nodes : List Int := [
    -5621, -5615, -5609, -5603, -5597, -5590, -5583, -5576, -5569, -5561, -5553, -5545, -5537, -5529, -5521, -5513,
    -5506, -5499, -5492, -5486, -5480, -5474, -5469, -5464, -5459, -5454, -5449, -5444, -5439, -5433, -5426, -5418
  ]
def cert0M1b_tags : List Nat := [
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0M1b_ok :
    checkSegM cert0 (-5621) (-5418) cert0M1b_nodes cert0M1b_tags (408069957) = true := by decide

end Erdos36
