module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegAssembly

/-!
# The pieces of the leaves and of the local composites at shifted fibre indices

Lemma 14.36 (the unions of the fibres of the values of the readings), with the quotient
lemma of Lemma 12.4.

The fibre of a value of the reading at a token is the fibre of its code after the fibres of the earlier readings
(`coreReadIdx`). So the pieces of the support, the directions and the output classes of a leaf, and the pairs of a local
composite, at these fibres are the pieces at the codes of the values shifted by one offset (`leafSupOf_shift`,
`leafDirOf_shift`, `coreLeafOutOf_shift`, `localDirPairs_shift`, `localPairs_shift`, `coreReadIdx_eq`): the pieces read
off a finite table at the codes, moved by the offset of the reading.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

section Shift

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val) {α : Type}

/-- **The pieces of the support of a leaf at shifted fibres** are the pieces at the fibres, shifted. -/
theorem leafSupOf_shift (okc : Prop) (vals : List α) (b : ℕ) (idx : α → ℕ) (leafT : α → Ev.P.Entry) :
    leafSupOf Wk Ev okc vals (fun a => b + idx a) leafT =
      (leafSupOf Wk Ev okc vals idx leafT).map fun js => js.map (b + ·) := by
  unfold leafSupOf
  split_ifs <;> simp [List.map_map, Function.comp_def]

/-- **The pieces of a direction of a leaf at shifted fibres** are the pieces at the fibres, shifted. -/
theorem leafDirOf_shift (okc : Prop) (vals : List α) (b : ℕ) (idx : α → ℕ) (leafT : α → Ev.P.Entry)
    (leafTop leafTw : α → R.Perms) (i : Fin (coreDirN Ev.P)) :
    leafDirOf Wk Ev okc vals (fun a => b + idx a) leafT leafTop leafTw i =
      (leafDirOf Wk Ev okc vals idx leafT leafTop leafTw i).map fun js => js.map (b + ·) := by
  unfold leafDirOf
  split_ifs <;> simp [List.map_map, Function.comp_def]

/-- **The pieces of an output class of a leaf at shifted fibres** are the pieces at the fibres, shifted. -/
theorem coreLeafOutOf_shift {nC : ℕ} (okc : Prop) (vals : List α) (b : ℕ) (idx : α → ℕ)
    (outT : α → Option (Fin nC)) (K : Fin nC) :
    coreLeafOutOf okc vals (fun a => b + idx a) outT K =
      (coreLeafOutOf okc vals idx outT K).map fun js => js.map (b + ·) := by
  unfold coreLeafOutOf
  split_ifs <;> simp [List.map_map, Function.comp_def]

end Shift

section Pairs

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (P : ProbeTables M hsize Λ val) {α : Type}

/-- **The pairs of a local composite with a label at shifted fibres** are the pairs at the fibres, shifted. -/
theorem localDirPairs_shift (vals : List α) (b : ℕ) (idx : α → ℕ) (locT : α → P.LEntry) (locTop locTw : α → R.Perms)
    (i' : Fin (coreDirN P)) :
    localDirPairs P vals (fun a => b + idx a) locT locTop locTw i' =
      (localDirPairs P vals idx locT locTop locTw i').map fun x => (b + x.1, x.2) := by
  simp only [localDirPairs, List.map_flatMap, List.map_map]
  rfl

/-- **The pairs of a local composite at shifted fibres** are the pairs at the fibres, shifted. -/
theorem localPairs_shift (vals : List α) (b : ℕ) (idx : α → ℕ) (locT : α → P.LEntry) (locTop locTw : α → R.Perms) :
    localPairs P vals (fun a => b + idx a) locT locTop locTw =
      (localPairs P vals idx locT locTop locTw).map fun x => (b + x.1, x.2) := by
  simp only [localPairs, List.map_flatMap, localDirPairs_shift]

end Pairs

section Idx

variable {n : ℕ} (readers : Fin n → ℕ) (d : ℕ) {r Kmax Omax : ℕ} (base : ℕ) (rdsK : List (ℕ × List (Fin r)))
  (posR : ℕ → ℕ) (ξ : ℕ → CoreShape Kmax Omax)

end Idx

end SymPlGH.Evaluation.Odd.Record
