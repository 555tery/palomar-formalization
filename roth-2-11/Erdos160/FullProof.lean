module

public import Erdos160.SelectGlue
public import Erdos160.Finish

/-!
# Unconditional quantitative Roth bound with exponent 2/11

The density increment is proved on every sufficiently regular finite cyclic
Bohr region needed by the iteration. The last theorem is its independent
Erdős #160 application; neither asserts the asymptotic order of h(N).
-/

@[expose] public section

namespace E160.Audit

theorem analytic_step : AnalyticStep := by
  intro n _ hodd x A L hA hsub hf hL hloss _
  rcases init_to_selected hA hsub hf hodd hL hloss with hDone | ⟨q,p,s⟩
  · exact hDone
  · exact outcome_of_selected hL q p s

theorem roth_two_elevenths : RothExponent (2 / 11) :=
  roth_of_step analytic_step

theorem erdos160_two_elevenths : ColourExponent (2 / 11) :=
  colour_of_step analytic_step

end E160.Audit

#print axioms E160.Audit.analytic_step
#print axioms E160.Audit.roth_two_elevenths
#print axioms E160.Audit.erdos160_two_elevenths
