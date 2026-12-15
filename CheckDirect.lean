import Lean.Elab.Command
import Lean.Util.CollectAxioms
import GLforall

open Lean
-- Fail even on an indirect use of choice, sorryAx, or any extra axiom.
run_cmd do
  for decl in [`GL.approximant, `GL.approximate_elimination, `GL.normalize,
      `GL.cut_elimination, `GL.eliminate, `GL.Direct.simulate, `GL.Direct.expand,
      `GL.Direct.complete, `GL.Direct.compile] do
    let deps ← collectAxioms decl
    for ax in deps do
      unless ax == `propext || ax == `Quot.sound do
        throwError "{decl} depends on {ax}"
    logInfo m!"{decl}  {deps}"
