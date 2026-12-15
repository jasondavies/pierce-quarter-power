/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Solution
import Lean.Util.CollectAxioms

/-!
# Check the allowed axioms

The guarded queries check the reported lists for the main results.
The traversal also covers auxiliary declarations. It is adapted from
the proof audit in Jason Davies's earlier Pierce development.
-/

set_option autoImplicit false

/-- info: 'PierceQuarter.P_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PierceQuarter.P_sharp

/-- info: 'PierceQuarter.visits_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PierceQuarter.visits_sharp

/-- info: 'PierceQuarter.P_le_quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PierceQuarter.P_le_quarter

/-- info: 'PierceQuarter.visits_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PierceQuarter.visits_le

/-- info: 'PierceQuarter.exists_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PierceQuarter.exists_run

/-- info: 'PierceQuarter.unique_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PierceQuarter.unique_run

/-- info: 'PierceQuarter.quarter_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PierceQuarter.quarter_power

/-- info: 'PierceQuarter.dyadic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PierceQuarter.dyadic

/-- info: 'PierceQuarter.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PierceQuarter.uniform

/-- info: 'PierceQuarter.local_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PierceQuarter.local_bound

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut verified : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some mod := modules[idx.toNat]? | throwError "No module for {name}"
    let proof := (`PierceQuarter).isPrefixOf mod
    let spec := mod == `Solution
    if !proof && !spec then continue
    let axioms ← collectAxioms name
    let bad := axioms.filter fun a => !allowed.contains a
    unless bad.isEmpty do
      throwError "Disallowed axioms in {name}: {bad}"
    if proof then checked := checked + 1
    if spec then verified := verified + 1
  unless checked > 0 ∧ verified > 0 do
    throwError "No declarations found in one or both project libraries"
  logInfo m!"Checked {checked} implementation and {verified} solution declarations. Allowed axioms {allowed}."
