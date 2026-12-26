module

import BurnsideRankTwo.Statement
import Mathlib.Tactic

namespace BurnsideRankTwo

example : orderExponent 2 1 = 2 := by decide
example : orderExponent 2 2 = 10 := by decide
example : orderExponent 2 3 = 63 := by decide
example : orderExponent 2 4 = 374 := by decide
example : orderExponent 5 2 = 526 := by decide
example : orderExponent 3 3 = 888 := by decide
example : orderExponent 2 5 = 2017 := by decide
example : orderExponent 2 6 = 10164 := by decide
example : orderExponent 2 7 = 48983 := by decide
example : orderExponent 7 2 = 2155 := by decide
example : orderExponent 3 4 = 11394 := by decide

end BurnsideRankTwo
