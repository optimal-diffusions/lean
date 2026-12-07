import SqrtDiffusion.Posterior.DirectComputedHull.Package

/-!
# Direct computed-cache hull control (T5 item 3), umbrella module

See `docs/implementation/T5-direct-computed-hull.md`.  Builds on the user-supplied modules
`Posterior/DirectComputedCache{Hull,Control,Holomorphic}.lean` and adds uniform analytic bounds, covariance,
real-time exponential moments, the computed Euler iterate, the single fine panel, and the discharge of the
guards from `CoarseTrajectoryScale`.
-/
