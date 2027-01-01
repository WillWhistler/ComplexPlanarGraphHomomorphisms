module

public import SymPlGH.Paper.OddMomentContainmentAt
public import SymPlGH.Decision.Compile.Bal.RowsSpan

/-!
# Theorem 43.4: the certified space of a certificate, and the containment

A certificate of the present case in row form names, in its layout, the representatives `r_a` (the leaves
`u_a : 1 → T_a`), the decoding slot `L_{χχ}` (a left inverse of the encoding of the tested word `χ χ`) and the
encodings `J_w`; its model reads the encodings of strings into standard strings (`encodings`, the blocks of
`E_X : X → ⊕ R_i B`), and the spaces `ctx(R_i U, R_j V)` of the memberships are spanned by the listed terms
`(b ⊗ 1)(1 ⊗ e)`, `e` in the span of the values of the lists of (M4) (`Model.LMem`). For matrices `A` of a shape and
data making its sentence true, **the certified space** (43.certified) is

  `𝒱 = span { L_{χχ} enc^* h enc J_{T_a} r_a : a a representative, h ∈ ctx }`,

`h` running through the maps between the sums of standard strings of the two encodings, that is, by linearity,
through the entries `p_j h q_k^*` with `h ∈ ctx(R_j U, R_k V)` (`certTerms`). The palette of a code carries the
conjugate edge and the conjugate weights, so the matrices of the printed certificate are the entrywise conjugates of
the matrices `A` of the shape, and its certified space is the span of the entrywise conjugates (`certifiedSpace43`).

`testSpan_subset_certTerms`: every decoded test value `M_{ℓ+1+k} h M_{r_a+1+j}` of the shape is a member
`L_{χχ} q_k^* h p_j J_{T_a} r_a` of `𝒱`, by the block identities and the clause (T) of the encoding.

`theorem_43_4_printed` is Theorem 43.4 with this certified space: if a valid shape of a certificate of this case, completed,
has a true sentence, then the matrix has finite type; and for every choice of matrices that make the sentence true,
the certified space, read at the colours, contains the power `pw(f)` of the value `f` of every connected gadget with
two terminals whose degrees are multiples of the period `ℓ = ordL c` of Section 43.1.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentCert

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram
open SymPlGH.Decision.Compile.Bal.RowsTok SymPlGH.Decision.Compile.Bal.RowsEnc
open SymPlGH.Decision.Compile.Bal.RowsRd
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.RealTest SymPlGH.Assembly
open SymPlGH.Decision.Compile.Bal.OrdPal

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData}

local notation "Gw" => real (gl M.R M.D)

/-- The tokens of `J_{T_a} u_a`, the encoding of the string of a leaf applied to its representative (the right side
of the clause (T) of the leaf). -/
def juToks (s : Shape) (lay : RowsLayout) (y : ℕ × ℕ × List ℕ) : List MTok :=
  (encOf s.view lay.1.2.2.2.2 lay.1.1 y.2.2).1.1 ++ [(0, y.1, 0), (2, 0, 0)]

variable (M Dt) in
/-- **The members of the certified space** (43.certified) at the matrices `A` and the data `Dt`: the decoded values
`L_{χχ} · q^* h p · J_{T_a} r_a`, for a representative `a` of the layout, a block `p` of the encoding of `T_a`, a
block `q` of the encoding of the tested word, and `h` in the space `ctx` between the two standard strings. -/
def certTerms : Set FM :=
  {W | ∃ lay : RowsLayout, s.layout RowsLayout = some lay ∧ ∃ y ∈ lay.2.1,
    ∃ p ∈ encodings Dt.P Dt.E (s.canonG y.2.2), ∃ q ∈ encodings Dt.P Dt.E (s.canonG lay.2.2.1),
    ∃ h : normal M.R M.D p.1 p.2.1 ⟶ normal M.R M.D q.1 q.2.1, M.LMem p.1 p.2.1 q.1 q.2.1 h ∧
    ∃ (a b : ℕ) (G : FM), mres (fOps (s.mat A)) s.rows s.cols (juToks s lay y) = some (a, b, G) ∧
      W = fmul (s.rows lay.1.2.1) (M.r.osz (Gw (s.canonG lay.2.2.1))) 1 (s.mat A lay.1.2.1)
        (fmul (M.r.osz (Gw (s.canonG lay.2.2.1))) (M.r.osz (Gw (s.canonG y.2.2))) 1
          (M.r.read (p.2.2 ≫ h ≫ M.d.adjoint q.2.2)) (fbox a b G))}

variable (M Dt) in
/-- **The certified space** of the printed certificate, whose matrices are the entrywise conjugates of those of the
shape: the span of the entrywise conjugates of the members `certTerms`. -/
def certifiedSpace43 : Submodule ℂ FM :=
  Submodule.span ℂ {G | ∃ T ∈ certTerms M Dt, G = fun i j => star (T i j)}

/-- An element of a `Forall₂`-related list at the index of an element of the other. -/
theorem exists_of_forall₂_zipIdx {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {b : β} {j : ℕ} (hb : (b, j) ∈ l₂.zipIdx) : ∃ a ∈ l₁, R a b := by
  have hj := List.mem_zipIdx_iff_getElem?.1 hb
  simp only at hj
  have hlen := h.length_eq
  have hj2 : j < l₂.length := (List.getElem?_eq_some_iff.1 hj).1
  have hj1 : j < l₁.length := hlen ▸ hj2
  have hR := (List.forall₂_iff_get.1 h).2 j hj1 hj2
  refine ⟨l₁[j], List.getElem_mem hj1, ?_⟩
  have e : l₂[j] = b := (List.getElem?_eq_some_iff.1 hj).2
  simpa [e] using hR

/-- A slot fixed by an identity `k = T` is the value of `T` in its box. -/
theorem mat_eq_of_slotId (hEx : s.Extra A) {k : ℕ} {T : List MTok} (he : ([(0, k, 0)], T) ∈ s.extra) :
    ∃ (G : FM), mres (fOps (s.mat A)) s.rows s.cols T = some (s.rows k, s.cols k, G) ∧
      s.mat A k = fbox (s.rows k) (s.cols k) G := by
  obtain ⟨a, b, F, G, h1, h2, h3⟩ := hEx _ he
  have h0 := mres_of_ev (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) k 0)
  rw [h0] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl, rfl⟩ := h1
  refine ⟨G, h2, ?_⟩
  rw [← h3, fbox_of_boxed (boxed_mat (s := s) (A := A) k)]

/-- **Every decoded test value is a member of the certified space** (`L_{χχ} q_k^* h p_j J_{T_a} r_a`): for a shape
whose layout passes the block checks and has literal basis columns, whose clauses (T) are among its identities,
and for matrices and data making its sentence true. -/
theorem testSpan_subset_certTerms (hD : Dt.Matches) (hck : M.ListedChecksAt Dt) (hEx : s.Extra A)
    {L : List ℝ} (hL : s.Lits L A) {lay : RowsLayout}
    (hlay : s.layout RowsLayout = some lay) (hbas : basisOK s.view lay = true) (hblk : blkOK s lay = true)
    (hT : ∀ e ∈ testReq s.view lay, e ∈ s.extra) (pairs : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    testSpan M (testsAtFn s lay pairs) ⊆ certTerms M Dt := by
  simp only [blkOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hblk
  obtain ⟨⟨⟨⟨⟨hu, hokb⟩, hk⟩, hns⟩, hreq⟩, hqp⟩ := hblk
  have hS := hck.slots
  have hX : ∀ e, e ∈ blkReq s lay ++ sizeReq s lay → e ∈ s.extra := fun e he => by
    have h := hreq e he
    simp only [memE, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨e', he', rfl⟩ := h
    exact he'
  have hA : ActAll s := by
    intro c hc i hi
    have hm : ∀ e ∈ actIds s c, e ∈ s.extra := fun e he => hX e (List.mem_append_right _
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨c, List.mem_range.2 (by omega), he⟩)))
    have h1 := OrdPal.sizeId_sizes hEx (hm _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩))
    have h2 := OrdPal.sizeId_sizes hEx (hm _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩))
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  have hb : BasisOK (s := s) (A := A) lay.1.2.2.2.1 :=
    OrdPal.basis_ucol hbas hL fun i hi => OrdPal.sizeId_sizes hEx (hX _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))))
  rintro W ⟨t, ht, h, hh, rfl⟩
  simp only [testsAtFn, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨y, hy, ⟨bp, j⟩, hbpj, ⟨bq, k⟩, hbqk, rfl⟩ := ht
  have hPR := encodings_rd (M := M) (Dt := Dt) hk hb hA hns hD hS y.2.2
  have hQR := encodings_rd (M := M) (Dt := Dt) hk hb hA hns hD hS lay.2.2.1
  obtain ⟨⟨i, U, pm⟩, hp, rfl, rfl, hpm⟩ := exists_of_forall₂_zipIdx hPR hbpj
  obtain ⟨⟨i', V, qm⟩, hq, rfl, rfl, hqm⟩ := exists_of_forall₂_zipIdx hQR hbqk
  have eT : M.r.osz (Gw (s.canonG y.2.2)) = s.csz (s.gl' (s.canonG y.2.2)) := by
    show szL M.r.dim (M.r.ol _) = _; rw [M.ol_greal, csz_eq M _ (Shape.inner_gl _)]
  have eX : M.r.osz (Gw (s.canonG lay.2.2.1)) = s.csz (s.gl' (s.canonG lay.2.2.1)) := by
    show szL M.r.dim (M.r.ol _) = _; rw [M.ol_greal, csz_eq M _ (Shape.inner_gl _)]
  have eN : ∀ (k : ℕ) (u : List ℕ), M.r.osz (normal M.R M.D (s.odec k) (s.canonS u)) =
      s.csz (s.rl (s.odec k) ++ s.sl (s.canonS u)) := fun k u => by
    show szL M.r.dim (M.r.ol _) = _
    rw [M.ol_normal, csz_eq M _ (Shape.inner_append.2 ⟨Shape.inner_rl _, Shape.inner_sl _⟩)]
  have hrs := OrdPal.sizeId_sizes hEx (hX _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨y, hy, List.mem_cons_self⟩))))
  have hlc := OrdPal.colId_cols hEx (hX _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))
  have hr : Ev (s.mat A) s.rows s.cols [(0, y.2.1, 0)] (M.r.osz (Gw (s.canonG y.2.2)), 1, s.mat A y.2.1) :=
    ev_sizes (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) y.2.1 0) (hrs.1.trans eT.symm) hrs.2
  have hl : Ev (s.mat A) s.rows s.cols [(0, lay.1.2.1, 0)]
      (s.rows lay.1.2.1, M.r.osz (Gw (s.canonG lay.2.2.1)), s.mat A lay.1.2.1) :=
    ev_sizes (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) lay.1.2.1 0) rfl (hlc.trans eX.symm)
  -- the block identities
  have hρ := hX _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨y, hy,
    List.mem_cons_of_mem _ (List.mem_map.2 ⟨(bp, j), hbpj, rfl⟩)⟩)))
  have hla := hX _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_map.2 ⟨(bq, k), hbqk, rfl⟩))))
  have E1 := extra_of_ev hEx hρ (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) _ 0) (ev_mul hpm hr 0 0)
  have E2 := extra_of_ev hEx hla (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) _ 0)
    (ev_mul hl (rd_adj hqm) 0 0)
  simp only at E1 E2
  have mρ : s.mat A (y.2.1 + 1 + j) = fmul (M.r.osz (normal M.R M.D (s.odec bp.1) (s.canonS bp.2.1)))
      (M.r.osz (Gw (s.canonG y.2.2))) 1 (M.r.read pm) (s.mat A y.2.1) := by
    rw [← fbox_of_boxed (boxed_mat (s := s) (A := A) (y.2.1 + 1 + j)), E1.2.2, E1.1, E1.2.1,
      fbox_of_boxed (boxed_fmul _ _ _ _ _)]
  have mla : s.mat A (lay.1.2.1 + 1 + k) = fmul (s.rows lay.1.2.1) (M.r.osz (Gw (s.canonG lay.2.2.1)))
      (M.r.osz (normal M.R M.D (s.odec bq.1) (s.canonS bq.2.1))) (s.mat A lay.1.2.1)
        (M.r.read (M.d.adjoint qm)) := by
    rw [← fbox_of_boxed (boxed_mat (s := s) (A := A) (lay.1.2.1 + 1 + k)), E2.2.2, E2.1, E2.2.1,
      fbox_of_boxed (boxed_fmul _ _ _ _ _)]
  -- the clause (T) of the leaf
  have hTy : ([(0, y.2.1, 0)], juToks s lay y) ∈ s.extra :=
    hT _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨y, hy, rfl⟩))
  obtain ⟨G, hG, hmr⟩ := mat_eq_of_slotId hEx hTy
  refine ⟨lay, hlay, y, hy, ⟨_, _, pm⟩, hp, ⟨_, _, qm⟩, hq, h, Submodule.subset_span hh, _, _, G, hG, ?_⟩
  rw [← hmr]
  simp only [M.r.read_comp]
  rw [mla, mρ, E1.2.1, E2.1, ← eN, ← eN]
  exact (fmul_chain _ _ _ _ _ _ _ _ _ _).symm

/-- The decoded test values of a valid shape lie in its certified space, conjugated. -/
theorem printedSpace_le_certifiedSpace {c : SheetCode} (hv : rowsValid (ordData ordMore ordMore_computable) c s = true)
    (hD : Dt.Matches) (hck : M.ListedChecksAt Dt) (hEx : s.Extra A) {L : List ℝ} (hL : s.Lits L A) :
    PowPal.printedSpace M (rowsTests (ordData ordMore ordMore_computable) c s) ≤ certifiedSpace43 M Dt := by
  unfold rowsValid at hv
  rcases hlay : s.layout RowsLayout with _ | lay
  · rw [hlay] at hv; exact absurd hv (by simp)
  rw [hlay] at hv
  simp only [Option.elim, rowsValidAt, layoutOK, Bool.and_eq_true, List.all_eq_true] at hv
  obtain ⟨⟨⟨⟨-, hbas⟩, henc⟩, hblk⟩, -⟩ := hv
  have hT : ∀ e ∈ testReq s.view lay, e ∈ s.extra := fun e he => by
    have h := henc e (List.mem_append_right _ he)
    simp only [memE, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨e', he', rfl⟩ := h
    exact he'
  have hsub := testSpan_subset_certTerms (M := M) (Dt := Dt) hD hck hEx hL hlay hbas hblk hT
    ((ordData ordMore ordMore_computable).pairs c)
  unfold rowsTests PowPal.printedSpace certifiedSpace43
  rw [hlay]
  refine Submodule.span_mono ?_
  rintro _ ⟨T, hT', rfl⟩
  exact ⟨T, hsub hT', rfl⟩

/-- **Theorem 43.4 (containment, nonzero moment at an odd degree).** At a code `c` of the branch of a nonzero moment
at an odd degree denoting an ordinary sheet (a nonbipartite twinned Hadamard matrix whose Hadamard factor has order at
least two, with a nonzero moment at an odd degree), let a valid shape `s` of a certificate of this case, completed,
have a true sentence at the described numbers `L`. Then the matrix has finite type; and for every choice of matrices
`A`, with the model `M` and the data `Dt` read from them, that make the sentence true (the literal entries, the further
identities, the action checks, the checks of the symmetry and the listed checks), the certified space
`certifiedSpace43 M Dt` (43.certified), read at the colours through their twin classes, contains the power `pw(f)` of
the value `f` of every connected gadget with two distinct terminals whose degrees are a multiple `k ℓ` of the period
`ℓ = ordL c` of Section 43.1, its values lying in `ℚ(ζ_ℓ)`. -/
theorem theorem_43_4_printed {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode) (s : Shape)
    (L : List ℝ) (hb : branchOf c = .ordinaryOdd) (hd : Denotes c (.ordinary P))
    (hS : (EdgeProblem.ordinary P).IsSheet) (hD : Described c (.ordinary P) L)
    (hv : (rowsSpec (ordData ordMore ordMore_computable)).valid c s = true)
    (hcomp : (s.compileV ((rowsSpec (ordData ordMore ordMore_computable)).tests c s)).Holds (envOf L)) :
    (EdgeProblem.ordinary P).FRT ∧ 0 < nCls c ∧
      ∀ (A : ℕ → FM) (M : Model s A) (Dt : M.WData), s.Lits L A → s.Extra A → s.ActionChecks A →
        s.SymChecks A → Dt.Matches → M.ListedChecksAt Dt →
        ∀ [NeZero (nCls c)], ∃ π : Fin q → Fin (nCls c), (∀ x, (π x : ℕ) = clsN c x) ∧
          ∀ (k : ℕ) (t : Matrix (Fin q) (Fin q) P.field.K),
            t ∈ SymPlGH.FiniteType.ordinaryExactTables (Matrix.of P.interaction.table) (k * ordL c) →
            ∀ ft : Fin q × Fin q → SymPlGH.Decision.Arithmetic.cycField (ordL c),
            (∀ x y, P.field.complexEmbedding (t x y) = (ft (x, y) : ℂ)) →
              ∃ G ∈ certifiedSpace43 M Dt,
                ∀ w : Fin (SymPlGH.Decision.Arithmetic.mixedPrefix (ordL c) + 1) → Fin q × Fin q,
                  G (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).1
                      (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).2 =
                    SymPlGH.Decision.Replica.mixedReplica (ordL c)
                      (SymPlGH.Decision.Arithmetic.mixedExp (ordL c)) ft w := by
  obtain ⟨hfrt, hk, -⟩ := ordOdd_theorem_containmentAt P c s L hb hd hS hD hv hcomp
  have hv' : rowsValid (ordData ordMore ordMore_computable) c s = true := by rwa [rowsSpec_valid] at hv
  refine ⟨hfrt, hk, fun A M Dt hLits hExtra hAct hSym hDt hck _ => ?_⟩
  obtain ⟨π, hπ, hall⟩ :=
    ordOdd_printed_contains_powersAt P c s L A M Dt hd hS hD hv' hLits hExtra hAct hSym hDt hck
  refine ⟨π, hπ, fun k t ht ft hft => ?_⟩
  obtain ⟨G, hG, hread⟩ := hall k t ht ft hft
  exact ⟨G, printedSpace_le_certifiedSpace hv' hDt hck hExtra hLits hG, hread⟩

end SymPlGH.Paper.OddMomentCert
