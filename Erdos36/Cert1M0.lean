import Erdos36.Cert1Data

namespace Erdos36

def cert1M0a_nodes : List Int := [
    -1024, -925, -884, -865, -858, -856, -855, -854, -850, -841, -831, -824, -821, -820, -818, -813,
    -803, -788, -768, -749, -734, -723, -715, -710, -707, -705, -703
  ]
def cert1M0a_tags : List Nat := [
    0, 0, 2, 0, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 0,
    0, 0, 2, 0, 0, 0, 0, 0, 0, 2
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert1M0a_ok :
    checkSegM cert1 (-1024) (-703) cert1M0a_nodes cert1M0a_tags (151149008925) = true := by decide

def cert1M0b_nodes : List Int := [
    -703, -702, -700, -697, -693, -688, -682, -676, -671, -667, -664, -661, -659, -658, -657, -655,
    -653, -650, -646, -642, -637, -631, -626, -621, -617, -614, -612
  ]
def cert1M0b_tags : List Nat := [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2,
    2, 2, 0, 0, 2, 0, 2, 0, 2, 2
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert1M0b_ok :
    checkSegM cert1 (-703) (-612) cert1M0b_nodes cert1M0b_tags (54482039648) = true := by decide

def cert1M0c_nodes : List Int := [
    -612, -611, -610, -608, -605, -601, -595, -587, -577, -565, -553, -542, -534, -528, -524, -522,
    -521, -519, -515, -509, -501, -493, -489, -487, -486, -484, -478
  ]
def cert1M0c_tags : List Nat := [
    2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2,
    2, 2, 0, 0, 0, 0, 0, 2, 1, 1
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert1M0c_ok :
    checkSegM cert1 (-612) (-478) cert1M0c_nodes cert1M0c_tags (400923036935) = true := by decide

end Erdos36
