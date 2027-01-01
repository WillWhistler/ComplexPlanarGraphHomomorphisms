module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreePassedLadder

/-!
# Trees with bonds and their conjugates on doubled node numbers

Lemma 15.23 (the kernel `Tr(M_z M_w)` pairs one state with the conjugate of the other).

The conjugate of the bond value of a tree is the bond value of the same tree whose nodes carry the conjugated
coefficients and whose leaf matrices are conjugated (`semB_conj`), on the node numbers doubled by a flag
(`codedAlphabet2`: the flag `true` conjugates the coefficient through the conjugation of the record datum).

* `cj`, `codedAlphabet2`, `encN2`.
* `wf_mapNode2`, `leafDims_mapNode2`, `leafTypes_mapNode2`, `sem_mapNode2`, `prodL_map`, `semB_conj`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **The identity or the conjugation** of the field, by a flag. -/
def cj (b : Bool) : L.K →+* L.K := if b then R.conj else RingHom.id L.K

variable {d : ℕ} (pc : R.Perms → Fin d)

/-- **The distributed alphabet on doubled node numbers**: the flag `true` conjugates the coefficient. -/
abbrev codedAlphabet2 : DAlphabet L.K where
  edge := Option (Option (Fin R.letters))
  node := Bool × Fin (8 * R.dpayBound d)
  dim := R.dEdgeDim
  input n := R.dInput (R.dNodeOf pc n.2.val)
  outputs n := R.dOutputs (R.dNodeOf pc n.2.val)
  coeff n e js := R.cj n.1 (R.dCoeff laws (R.dNodeOf pc n.2.val) e js)

/-- The doubled number of a node type. -/
def encN2 (b : Bool) (ν : DNode R) : Bool × Fin (8 * R.dpayBound d) := (b, R.encN pc ν)

variable {pc}

/-- The outputs of a conjugate-encoded node are its outputs. -/
theorem outputs_encN2 (hpc : Function.Injective pc) (b : Bool) (ν : DNode R) :
    (R.codedAlphabet2 laws pc).outputs (R.encN2 pc b ν) = R.dOutputs ν := by
  simp [encN2, encN, R.dNodeOf_dcode pc hpc]

/-- The coefficient of a conjugate-encoded node is the conjugated coefficient. -/
theorem coeff_encN2 (hpc : Function.Injective pc) (b : Bool) (ν : DNode R) (e : ℕ) (js : List ℕ) :
    (R.codedAlphabet2 laws pc).coeff (R.encN2 pc b ν) e js = R.cj b (R.dCoeff laws ν e js) := by
  simp [encN2, encN, R.dNodeOf_dcode pc hpc]

mutual
/-- Encoding the nodes of a well-formed tree gives a well-formed tree. -/
theorem wf_mapNode2 (hpc : Function.Injective pc) (b : Bool) : ∀ T : DTree (DNode R),
    DTree.WF (R.distAlphabet laws) T → DTree.WF (R.codedAlphabet2 laws pc) (T.mapNode (R.encN2 pc b))
  | .leaf, _ => trivial
  | .node ν cs, h => by
    refine ⟨?_, wfL_mapNodeL2 hpc b cs h.2⟩
    rw [R.outputs_encN2 laws hpc, DTree.length_mapNodeL]
    exact h.1
/-- Encoding the nodes of well-formed trees gives well-formed trees. -/
theorem wfL_mapNodeL2 (hpc : Function.Injective pc) (b : Bool) : ∀ cs : List (DTree (DNode R)),
    DTree.WFL (R.distAlphabet laws) cs →
      DTree.WFL (R.codedAlphabet2 laws pc) (DTree.mapNodeL (R.encN2 pc b) cs)
  | [], _ => trivial
  | c :: cs, h => ⟨wf_mapNode2 hpc b c h.1, wfL_mapNodeL2 hpc b cs h.2⟩
end

mutual
/-- Encoding the nodes keeps the leaf dimensions. -/
theorem leafDims_mapNode2 (hpc : Function.Injective pc) (b : Bool) : ∀ (e : ℕ) (T : DTree (DNode R)),
    DTree.leafDims (R.codedAlphabet2 laws pc) e (T.mapNode (R.encN2 pc b)) = DTree.leafDims (R.distAlphabet laws) e T
  | _, .leaf => rfl
  | _, .node ν cs => by
    change DTree.leafDimsL (R.codedAlphabet2 laws pc) ((R.codedAlphabet2 laws pc).outputs (R.encN2 pc b ν))
      (DTree.mapNodeL (R.encN2 pc b) cs) = DTree.leafDimsL (R.distAlphabet laws) (R.dOutputs ν) cs
    rw [R.outputs_encN2 laws hpc]
    exact leafDimsL_mapNodeL2 hpc b (R.dOutputs ν) cs
/-- Encoding the nodes keeps the leaf dimensions of a list. -/
theorem leafDimsL_mapNodeL2 (hpc : Function.Injective pc) (b : Bool) :
    ∀ (ts : List (Option (Option (Fin R.letters)))) (cs : List (DTree (DNode R))),
    DTree.leafDimsL (R.codedAlphabet2 laws pc) ts (DTree.mapNodeL (R.encN2 pc b) cs) =
      DTree.leafDimsL (R.distAlphabet laws) ts cs
  | [], cs => by cases cs <;> rfl
  | _ :: _, [] => by simp [DTree.leafDimsL, DTree.mapNodeL]
  | t :: ts, c :: cs => by
    change DTree.leafDims (R.codedAlphabet2 laws pc) (R.dEdgeDim t) (c.mapNode (R.encN2 pc b)) ++
      DTree.leafDimsL (R.codedAlphabet2 laws pc) ts (DTree.mapNodeL (R.encN2 pc b) cs) = _
    rw [leafDims_mapNode2 hpc b _ c, leafDimsL_mapNodeL2 hpc b ts cs]
    rfl
end

mutual
/-- Encoding the nodes keeps the leaf types. -/
theorem leafTypes_mapNode2 (hpc : Function.Injective pc) (b : Bool) :
    ∀ (t : Option (Option (Fin R.letters))) (T : DTree (DNode R)),
    DTree.leafTypes (R.codedAlphabet2 laws pc) t (T.mapNode (R.encN2 pc b)) =
      DTree.leafTypes (R.distAlphabet laws) t T
  | _, .leaf => rfl
  | _, .node ν cs => by
    change DTree.leafTypesL (R.codedAlphabet2 laws pc) ((R.codedAlphabet2 laws pc).outputs (R.encN2 pc b ν))
      (DTree.mapNodeL (R.encN2 pc b) cs) = DTree.leafTypesL (R.distAlphabet laws) (R.dOutputs ν) cs
    rw [R.outputs_encN2 laws hpc]
    exact leafTypesL_mapNodeL2 hpc b (R.dOutputs ν) cs
/-- Encoding the nodes keeps the leaf types of a list. -/
theorem leafTypesL_mapNodeL2 (hpc : Function.Injective pc) (b : Bool) :
    ∀ (ts : List (Option (Option (Fin R.letters)))) (cs : List (DTree (DNode R))),
    DTree.leafTypesL (R.codedAlphabet2 laws pc) ts (DTree.mapNodeL (R.encN2 pc b) cs) =
      DTree.leafTypesL (R.distAlphabet laws) ts cs
  | [], cs => by cases cs <;> rfl
  | _ :: _, [] => by simp [DTree.leafTypesL, DTree.mapNodeL]
  | t :: ts, c :: cs => by
    change DTree.leafTypes (R.codedAlphabet2 laws pc) t (c.mapNode (R.encN2 pc b)) ++
      DTree.leafTypesL (R.codedAlphabet2 laws pc) ts (DTree.mapNodeL (R.encN2 pc b) cs) = _
    rw [leafTypes_mapNode2 hpc b t c, leafTypesL_mapNodeL2 hpc b ts cs]
    rfl
end

mutual
/-- The semantics of a conjugate-encoded tree is the conjugate of the semantics. -/
theorem sem_mapNode2 (hpc : Function.Injective pc) (b : Bool) : ∀ (T : DTree (DNode R)) (e : ℕ) (ls : List ℕ),
    DTree.sem (R.codedAlphabet2 laws pc) (T.mapNode (R.encN2 pc b)) e ls =
      R.cj b (DTree.sem (R.distAlphabet laws) T e ls)
  | .leaf, e, ls => by
    change (if ls = [e] then (1 : L.K) else 0) = R.cj b (if ls = [e] then 1 else 0)
    split_ifs <;> simp
  | .node ν cs, e, ls => by
    change DTree.semL (R.codedAlphabet2 laws pc) (R.encN2 pc b ν) e []
      ((R.codedAlphabet2 laws pc).outputs (R.encN2 pc b ν)) (DTree.mapNodeL (R.encN2 pc b) cs) ls =
        R.cj b (DTree.semL (R.distAlphabet laws) ν e [] (R.dOutputs ν) cs ls)
    rw [R.outputs_encN2 laws hpc]
    exact semL_mapNodeL2 hpc b ν e [] (R.dOutputs ν) cs ls
/-- The semantics of conjugate-encoded trees is the conjugate of the semantics. -/
theorem semL_mapNodeL2 (hpc : Function.Injective pc) (b : Bool) (ν : DNode R) (e : ℕ) : ∀ (pre : List ℕ)
    (ts : List (Option (Option (Fin R.letters)))) (cs : List (DTree (DNode R))) (ls : List ℕ),
    DTree.semL (R.codedAlphabet2 laws pc) (R.encN2 pc b ν) e pre ts (DTree.mapNodeL (R.encN2 pc b) cs) ls =
      R.cj b (DTree.semL (R.distAlphabet laws) ν e pre ts cs ls)
  | pre, [], [], ls => by
    change (if ls = [] then (R.codedAlphabet2 laws pc).coeff (R.encN2 pc b ν) e pre else 0) =
      R.cj b (if ls = [] then R.dCoeff laws ν e pre else 0)
    rw [R.coeff_encN2 laws hpc]
    split_ifs <;> simp
  | _, [], _ :: _, _ => by
    change (0 : L.K) = R.cj b 0
    simp
  | _, _ :: _, [], _ => by
    change (0 : L.K) = R.cj b 0
    simp
  | pre, t :: ts, c :: cs, ls => by
    change ∑ j ∈ Finset.range (R.dEdgeDim t), DTree.sem (R.codedAlphabet2 laws pc) (c.mapNode (R.encN2 pc b)) j
        (ls.take (c.mapNode (R.encN2 pc b)).leaves) *
      DTree.semL (R.codedAlphabet2 laws pc) (R.encN2 pc b ν) e (pre ++ [j]) ts
        (DTree.mapNodeL (R.encN2 pc b) cs) (ls.drop (c.mapNode (R.encN2 pc b)).leaves) =
      R.cj b (∑ j ∈ Finset.range (R.dEdgeDim t), DTree.sem (R.distAlphabet laws) c j (ls.take c.leaves) *
        DTree.semL (R.distAlphabet laws) ν e (pre ++ [j]) ts cs (ls.drop c.leaves))
    simp only [DTree.leaves_mapNode, sem_mapNode2 hpc b c, semL_mapNodeL2 hpc b ν e _ ts cs, map_sum, map_mul]
end

/-- **The product of mapped leaf matrices is the mapped product.** -/
theorem prodL_map {β : Type} [Fintype β] [DecidableEq β] (f : L.K →+* L.K) (M : ℕ → ℕ → Matrix β β L.K) :
    ∀ (p : ℕ) (ls : List ℕ), DTree.prodL (fun q c => (M q c).map f) p ls = (DTree.prodL M p ls).map f
  | _, [] => by simp [DTree.prodL]
  | p, j :: ls => by
    rw [DTree.prodL, DTree.prodL, prodL_map f M (p + 1) ls, Matrix.map_mul]

/-- **The bond value on doubled node numbers** with mapped leaf matrices is the mapped bond value. -/
theorem semB_conj (hpc : Function.Injective pc) (b : Bool) {β : Type} [Fintype β] [DecidableEq β]
    (M : ℕ → ℕ → Matrix β β L.K) (d' : ℕ) (T : DTree (DNode R)) (p e : ℕ) :
    DTree.semB (R.codedAlphabet2 laws pc) (fun q c => (M q c).map (R.cj b)) d' (T.mapNode (R.encN2 pc b)) p e =
      (DTree.semB (R.distAlphabet laws) M d' T p e).map (R.cj b) := by
  rw [DTree.semB, DTree.semB, R.leafDims_mapNode2 laws hpc]
  ext i k
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, map_sum, map_mul,
    R.sem_mapNode2 laws hpc, prodL_map]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
