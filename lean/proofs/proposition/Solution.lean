import Target
import Conclusion

/- Ferran Hurtado's question, TOPP Problem 75.
The count is the one specified in the admitted EC1D target.
ElonSG's issue 2 and comment 7807353550 explained the two directions
of transfer between the finite count and the real problem, including
the use of an orientation margin and rounding. This proof implements
both directions independently. A polynomial perturbation and determinant
estimate provide the quantitative bound directly. -/
theorem wishpool_solution : wishpool_target_prop :=
  target_of_bound75 uniform_grid_bound75
