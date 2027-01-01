module

public import SymPlGH.Paper.Section15Theorem1520TreeMaps
public import SymPlGH.Evaluation.Odd.Record.HullTreeForm
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDictTable
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsFinite

/-!
# The finite list of Theorem 15.20, from finite type at a boundary (Step 6)

Step 6 of the proof of Theorem 15.20 reads the projection on the vector of a cluster as the matrix at the cut of a
realisable vector of the algebra of the pieces at the points of the cluster: the marginal of the whole projection of
the tree map, the value of one gadget that contains the whole labelled tree. Its boundary is fixed by the pieces at
the points of the cluster, and there are finitely many such boundaries; at each the realisable vectors lie on finitely
many lines by finite type. One unit vector is chosen for each line.

Over a record datum the realisable maps are the maps physical at fixed leg values. Every expression over the
signature of the datum, with its coupons, cups and caps and any labels, is physical, and so is its adjoint; at two
fixed words such maps lie on finitely many rays (finite type at the boundary). The normalized projection states of a
word of pieces at an atom, the realisable vectors of Step 6 read as projections, are therefore finitely many, and a
table stores each once with its column, a homogeneous unit vector, for all words up to a bound and all atoms. This
table is the finite list.

* `rays_finite_termOf`: the values of all expressions between two words, at all labels, lie on finitely many rays;
* `rays_finite_printedNodes`: in particular the nodes of size at most `N`, at each of the finitely many words of at
  most `N` letters (`finite_boundedWords`);
* `rays_finite_printedTreeMaps`: the tree maps into a word, cut by any central element, lie on finitely many rays;
* `length_maskW_maskOf_le`: the word of a cluster has at most as many pieces as the cluster has positions;
* `clusterBlock_stored`: **the vector of every cluster is a member of the list**: when the bent density of any state
  of a word of pieces, cut by an atom of the family, is read as `c F F^*` for a product `F` of homogeneous blocks on a
  built family of clusters with `‖F‖² = 1`, the marginal at each cluster of at most `bound` positions is the density
  of a stored unit vector of the table, at that atom and on the word of the cluster;
* `exists_boundaryList`: **the finite list** for every bound: a table of stored blocks over the family, one list
  serving all states, all tree maps and all cuts of the family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.Decision.Spaces
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.RecordDatum
open SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open SymPlGH.Evaluation.Odd.Record.HullProduct
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q : ℕ}

/-! ## Finitely many rays of the realisable maps at a boundary -/

section Rays

variable {CL : RecordCodeLegs R laws q} {PF : PhysicalFrame R q}

/-- No generators beyond the datum: they are realized physically. -/
theorem physicalGens_none : PhysicalGens PF (q := q) (fun _ => False) := fun h => h.elim

/-- **The values of the expressions between two words lie on finitely many rays** (finite type at the boundary):
every expression over the signature of the datum, at every labelling, is physical at fixed leg values. -/
theorem rays_finite_termOf (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (u v : List (Fin R.letters)) :
    (projectiveRay ℂ '' (cplx '' {f : R.OMap u v |
      ∃ (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e), f = SymPlGH.Evaluation.Odd.Record.termOf R laws e ℓ})).Finite :=
  (rays_finite_opinHolds C top finite (physicalGens_none (PF := PF)) u v).subset
    (Set.image_mono (Set.image_mono fun _ ⟨e, ℓ, h⟩ => h ▸ opinHolds_termOf CL (fun _ => False) e ℓ))

/-- The words of at most `N` letters are finitely many. -/
theorem finite_boundedWords (N : ℕ) : {w : List (Fin R.letters) | w.length ≤ N}.Finite :=
  List.finite_length_le (Fin R.letters) N

/-- **The nodes of bounded size lie on finitely many rays at each boundary** (Theorem 15.20, Step 6): at each of the
finitely many words of at most `N` letters (`finite_boundedWords`), the values of the nodes of the trees of size `N`
(`PrintedTree.node`), the state expressions on that word, at all labellings, lie on finitely many rays. -/
theorem rays_finite_printedNodes (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (N : ℕ) (w : List (Fin R.letters)) (hw : w.length ≤ N) :
    (projectiveRay ℂ '' (cplx '' {f : R.OMap [] w |
      ∃ (e : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount (PrintedTree.node (N := N) e hw).toExpr),
        f = SymPlGH.Evaluation.Odd.Record.termOf R laws (PrintedTree.node (N := N) e hw).toExpr ℓ})).Finite :=
  (rays_finite_termOf C top finite [] w).subset
    (Set.image_mono (Set.image_mono fun _ ⟨_, ℓ, h⟩ => ⟨_, ℓ, h⟩))

/-- **The tree maps into a word lie on finitely many rays**, cut by any central element: the tree map is one
expression, the gadget that contains the whole labelled tree. -/
theorem rays_finite_printedTreeMaps (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (N : ℕ) (word : List (Fin R.letters)) (z : R.Reg → L.K) :
    (projectiveRay ℂ '' (cplx '' {f : R.OMap [] word |
      ∃ u : PrintedTreeMap R N word, f = ocut R z (SymPlGH.Evaluation.Odd.Record.termOf R laws u.treeExpr u.labels)})).Finite :=
  (rays_finite_ocut (rays_finite_termOf C top finite [] word) z).subset
    (Set.image_mono (Set.image_mono fun _ ⟨u, h⟩ => ⟨_, ⟨u.treeExpr, u.labels, rfl⟩, h.symm⟩))

end Rays

/-! ## The word of a cluster -/

section Masks

variable {G : VGens R}

/-- The letters kept by a mask are at most its kept positions. -/
theorem length_maskW_le_count : ∀ (U : List (Fin G.pieces)) (m : List Bool), (maskW G U m).length ≤ m.count true
  | [], _ => Nat.zero_le _
  | _ :: U, true :: m => by
    simp only [maskW, List.length_cons, List.count_cons_self]
    exact Nat.succ_le_succ (length_maskW_le_count U m)
  | _ :: U, false :: m => by
    simp only [maskW, List.count_cons, Bool.false_eq_true, beq_iff_eq, ite_false, Nat.add_zero]
    simpa using length_maskW_le_count U m
  | _ :: U, [] => by
    simp only [maskW]
    exact length_maskW_le_count U []

/-- **The word of a cluster has at most as many pieces as the cluster has positions.** -/
theorem length_maskW_maskOf_le (U : List (Fin G.pieces)) (pos : List ℕ) :
    (maskW G U (maskOf U.length pos)).length ≤ pos.length := by
  classical
  refine (length_maskW_le_count U _).trans ?_
  have hc : (maskOf U.length pos).count true = ((List.range U.length).filter fun q => decide (q ∈ pos)).length := by
    unfold maskOf
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    simp [Function.comp_def]
  rw [hc]
  have hnd : ((List.range U.length).filter fun q => decide (q ∈ pos)).Nodup := (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine (Finset.card_le_card fun q hq => ?_).trans (List.toFinset_card_le pos)
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hq ⊢
  exact hq.2

end Masks

/-! ## The vector of every cluster is a member of the list -/

section List

variable {W : R.WholeLifts laws} {CL : RecordCodeLegs R laws q} {X : LegGens R q} {V : VerShared R laws}
  {proj : R.LetterProjections V.base} {pass : R.Passages V.base} {rd : R.PieceReaders V.base}
  {Ch : W.LocalCharts rd}

/-- **The vector of every cluster is a member of the list** (Theorem 15.20, Step 6): for any state `t` of a word of
pieces `U` (a tree map with realisable nodes of any size inside) whose bent density is neutral, cut by an atom `e` of
the family and read at `e` as `c F F^*` with `c ≠ 0` and `F` a product of homogeneous blocks on a built family of
clusters with `‖F‖² = 1`, the marginal of the density of `F` at a cluster of at most `bound` positions is the density
of a stored vector of the table, at the member `e` and on the word of the cluster, a unit vector. The marginal is the
realisable vector of Step 6: it is a cut of the physical bent density of the whole tree, taken by the neutral units. -/
theorem clusterBlock_stored (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hra : ∀ a, oadj laws (rd a) = rd a)
    {ρ : ∀ e : W.Atom, W.AtomReading Ch.ty V.spin V.parity e} {bound : ℕ} {F : W.Atom → Prop}
    (T : W.StoredTable CL X Ch V.spin (fun _ => V.parity) ρ bound F) (hρ : ∀ e, F e → (ρ e).Laws)
    {e : W.Atom} (he : F e) (U : List (Fin V.pieces)) (t : Expr R.signature [] (U.map V.base))
    (ℓ : Expr.Labels R.Perms R.readerCount t) (hN : W.NeutralMap (U := []) (W.bentTree Ch U t ℓ))
    {c : L.K} (hc0 : c ≠ 0) {ps : List (List ℕ)} (hB : Built U.length ps) (bl : List ((List ℕ → ℂ) × List ℕ))
    (hbl : bl.map Prod.snd = ps) (hhom : ∀ B ∈ bl, HomogAt V.spin V.parity U B.2 B.1)
    (hn1 : nsq V.spin U (blkProd (wordProfile V.parity U) bl) = 1)
    (hop : (ρ e).op U (ocut R e.1 (W.bentTree Ch U t ℓ)) = L.complexEmbedding c •
      vecMulVec (fun s => blkProd (wordProfile V.parity U) bl (wordIdxNats s))
        (Star.star fun s => blkProd (wordProfile V.parity U) bl (wordIdxNats s)))
    {b : (List ℕ → ℂ) × List ℕ} (hb : b ∈ bl) (hbd : b.2.length ≤ bound) :
    ∃ k : Fin T.count, T.member k = e ∧
      T.sites k = maskW (V.gensWith proj pass) U (maskOf U.length b.2) ∧
      (VDiag.maskD (V.gensWith proj pass) U (maskOf U.length b.2)).omega *
          spinorDensity (spin := V.spin) (parity := V.parity) U
            (fun s => blkProd (wordProfile V.parity U) bl (wordIdxNats s)) =
        spinorDensity (spin := V.spin) (parity := V.parity)
          (maskW (V.gensWith proj pass) U (maskOf U.length b.2)) (fun s => T.coeff k (wordIdxNats s)) ∧
      nsq V.spin (maskW (V.gensWith proj pass) U (maskOf U.length b.2)) (T.coeff k) = 1 := by
  obtain ⟨y, hy, hmarg⟩ := exists_normProj_marginal (proj := proj) (pass := pass) hA hW (hρ e he) rfl U hB
    (bentTree_mem_actDiag hA hW hC hrb hra U t ℓ hN e) hc0 (blkProd (wordProfile V.parity U) bl) hop hn1 bl hbl hhom
    (fun _ => rfl) hb
  have hM : (maskW (V.gensWith proj pass) U (maskOf U.length b.2)).length ≤ bound :=
    (length_maskW_maskOf_le (G := V.gensWith proj pass) U b.2).trans hbd
  obtain ⟨k, hkm, hks, hkc, -, hk1⟩ := T.block_of_normProj hW hρ he hM hy
  refine ⟨k, hkm, hks, ?_, hk1⟩
  rw [hmarg, hn1, one_smul]
  exact congrArg _ (funext fun s => (hkc s).symm)

/-- **The finite list of Theorem 15.20** (Step 6), for every bound on the clusters: a table of stored unit vectors
over the family of atoms, finitely many, depending on the datum, the readings and the bound alone; one list serves all
states, all tree maps and all cuts of the family (`clusterBlock_stored`). Its premises are finite type at the
boundaries of the physical frame. -/
theorem exists_boundaryList {PF : PhysicalFrame R q} (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X) (hW : W.Laws) {ρ : ∀ e : W.Atom, W.AtomReading Ch.ty V.spin V.parity e}
    (F : W.Atom → Prop) (hρ : ∀ e, F e → (ρ e).Laws) (bound : ℕ) :
    Nonempty (W.StoredTable CL X Ch V.spin (fun _ => V.parity) ρ bound F) :=
  exists_storedTable C top finite hX hW F hρ bound

end List

end SymPlGH.Paper.EntryForm
