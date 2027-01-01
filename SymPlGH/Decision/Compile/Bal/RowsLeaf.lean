module

public import SymPlGH.Decision.Compile.Bal.RowsCert

/-!
# Leaves, decoded inputs and the tested span of a certificate in row form

Section 43 with the encoding clauses (`encReq`) of `RowsSpec`. The leaves `u_a` of the
layout are literal states on the right-nested literal words of their codes (`leafWord`, `leafMap`).
Clause (T) says that the decoded input slot `r_a` is `J_{T_a} u_a` and that the decoding slot `ℓ` is a
left inverse of the encoding of the tested word (`dec_input`, `decLeft`).

* `RowCert`: the identities of a passing certificate in row form used by the soundness proof, at a model
  with data passing the listed checks, for a letter map `φ` from the literal letters into the model.
* `RowsHS`: the span of the listed terms at the tested words (Lemmas 43.1 and 43.2):
  the decoded value `M_ℓ · read f · M_{r_a}` of every map `f` encoded in `H` between the word of a leaf and
  the tested word lies in a given set of flat matrices.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.RowsCert

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram SymPlGH.Decision.Rows
open RowsTok RowsEnc RowsCoh RowsLit SymPlGH.Decision.Compile.Bal.OrdPal
open SymPlGH.Decision.Spaces.Pair (wmap)

section Defs

variable {s : Shape} {Λ κ : Type} (φ : Λ ⊕ κ → s.Sym ⊕ s.Rem)

/-- The literal letters of a list of codes (empty when the codes are not those of literal letters). -/
def litList (cs : List ℕ) : List (Λ ⊕ κ) :=
  open Classical in if h : ∃ l : List (Λ ⊕ κ), l.map (mcode ∘ φ) = cs then Classical.choose h else []

/-- If `cs` is a list of letter codes, the literal list of `cs` has the codes `cs`. -/
theorem litList_spec {cs : List ℕ} (h : ∃ l : List (Λ ⊕ κ), l.map (mcode ∘ φ) = cs) :
    (litList φ cs).map (mcode ∘ φ) = cs := by
  unfold litList
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- The leaves of a layout. -/
abbrev LeafIdx (lay : RowsLayout) : Type := {y : ℕ × ℕ × List ℕ // y ∈ lay.2.1}

/-- The literal word of a leaf. -/
def leafWord {lay : RowsLayout} (a : LeafIdx lay) : Word (Λ ⊕ κ) := canonL (litList φ a.1.2.2)

/-- **The leaf** `u_a` as a literal state. -/
def leafMap (A : ℕ → FM) (nL : Λ ⊕ κ → ℕ) {lay : RowsLayout} (a : LeafIdx lay) :
    𝟙_ (Obj (fullOn (Λ ⊕ κ) nL)) ⟶ real (letterOn (Λ ⊕ κ) nL) (leafWord φ a) :=
  ofFMOn (s.mat A a.1.1)

end Defs

section Cert

variable {s : Shape} {A : ℕ → FM} (M : Model s A) (Dt : M.WData) (lay : RowsLayout)
variable {Λ κ : Type} (φ : Λ ⊕ κ → s.Sym ⊕ s.Rem) (nL : Λ ⊕ κ → ℕ)

local notation "v" => s.view
local notation "Gw" => real (gl M.R M.D)

/-- **The identities of a passing certificate in row form** used by soundness (Section 43, with the
encoding clauses), at a model with data passing the listed checks, for a letter map `φ`: the row
identities `Σ B u`, the encoding clauses (U), (I), (T), the literal unit columns of the reference, the
sizes of the unit, the encoding slots and the actions, the decoded unitor identities of the carrier letters
and of the unit, generators of the whole category between the words of the images, literal sizes, the
codes of the leaves and leaves with one column. -/
structure RowCert : Prop where
  extra : s.Extra A
  datum : Dt.Matches
  checks : M.ListedChecksAt Dt
  rows : ∀ e ∈ rowReq lay, e ∈ s.extra
  enc : ∀ e ∈ encReq v lay, e ∈ s.extra
  sizes : EncSizes lay.1.2.2.2.2 (carrier φ)
  eta_rows : s.rows lay.1.1 = s.kdim
  eta_cols : s.cols lay.1.1 = 1
  basis : BasisOK (s := s) (A := A) lay.1.2.2.2.1
  lu : ∀ x, carrier φ x → luId v lay.1.2.2.2.1 lay.1.1 (mcode x) (jOf lay.1.2.2.2.2 (mcode x)) ∈ s.extra
  ru : ∀ x, carrier φ x → ruId v lay.1.2.2.2.1 lay.1.1 (mcode x) (jOf lay.1.2.2.2.2 (mcode x)) ∈ s.extra
  lu0 : luId v lay.1.2.2.2.1 lay.1.1 0 lay.1.1 ∈ s.extra
  ru0 : ruId v lay.1.2.2.2.1 lay.1.1 0 lay.1.1 ∈ s.extra
  cat : ∀ g ∈ lay.2.2.2.2.1, ∃ e ∈ s.catGens, e.2.2 = g.1 ∧ s.canonG e.1 = s.canonG g.2.2.1 ∧
    s.canonG e.2.1 = s.canonG g.2.2.2
  lit : ∀ x, s.cols (jOf lay.1.2.2.2.2 (mcode (φ x))) = nL x
  leafCodes : ∀ y ∈ lay.2.1, ∃ l : List (Λ ⊕ κ), l.map (mcode ∘ φ) = y.2.2
  leafCols : ∀ y ∈ lay.2.1, s.cols y.1 = 1

variable (S : Set FM)

/-- **The span of the listed terms at the tested words** (Lemmas 43.1 and 43.2): for every
leaf, the decoded value `M_ℓ · read f · M_{r_a}` of every map `f` encoded in `H` between the word of the leaf
and the tested word lies in the span of `S`. -/
def RowsHS : Prop :=
  ∀ y ∈ lay.2.1, ∀ f ∈ Hfam Dt.sym Dt.bs Dt.P Dt.E (s.canonG y.2.2) (s.canonG lay.2.2.1),
    fmul (s.rows lay.1.2.1) (M.r.osz (Gw (s.canonG lay.2.2.1))) 1 (s.mat A lay.1.2.1)
      (fmul (M.r.osz (Gw (s.canonG lay.2.2.1))) (M.r.osz (Gw (s.canonG y.2.2))) 1 (M.r.read f)
        (s.mat A y.2.1)) ∈ Submodule.span ℂ S

end Cert

section Proofs

set_option quotPrecheck false

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData} {lay : RowsLayout}
variable {Λ κ : Type} {φ : Λ ⊕ κ → s.Sym ⊕ s.Rem} {nL : Λ ⊕ κ → ℕ}

local notation "v" => s.view
local notation "Gw" => real (gl M.R M.D)
local notation "Ls" => lay.1.2.2.2.2
local notation "wsE" => SymPlGH.Decision.Diagram.wsize (nLe lay.1.2.2.2.2)
local notation "JE" => wenc M.r (gl M.R M.D) (nLe lay.1.2.2.2.2) (jLe' A lay.1.2.2.2.2) (s.mat A lay.1.1)

/-- Under a row certificate, the carrier size of each letter is its listed size. -/
theorem RowCert.hn (hC : RowCert M Dt lay φ nL) : ∀ x, nLc (carrier φ) Ls (φ x) = nL x := by
  intro x
  simp only [nLc, show carrier φ (φ x) from ⟨x, rfl⟩, ↓reduceIte, nLe]
  exact hC.lit x

/-- Every renamed letter is a carrier letter. -/
theorem carrier_map (l : List (Λ ⊕ κ)) : ∀ x ∈ l.map φ, carrier φ x := by
  intro x hx
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨z, rfl⟩

/-- The encoding identity of every leaf is required. -/
theorem mem_testReq_leaf {y : ℕ × ℕ × List ℕ} (hy : y ∈ lay.2.1) :
    ([(0, y.2.1, 0)], (encOf v Ls lay.1.1 y.2.2).1.1 ++ [(0, y.1, 0), (2, 0, 0)]) ∈ encReq v lay := by
  show _ ∈ unitReq v lay ++ intwReq v lay ++ testReq v lay
  exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ (List.mem_map.2 ⟨y, hy, rfl⟩)))

/-- The decoding identity of the tested word is required. -/
theorem mem_testReq_dec :
    ([(0, lay.1.2.1, 0)] ++ (encOf v Ls lay.1.1 lay.2.2.1).1.1 ++ [(2, 0, 0)],
      [(1, (encOf v Ls lay.1.1 lay.2.2.1).2.1.2.2, 0)]) ∈ encReq v lay := by
  show _ ∈ unitReq v lay ++ intwReq v lay ++ testReq v lay
  exact List.mem_append.2 (Or.inr List.mem_cons_self)

/-- **The decoded input of a leaf** (clause (T)): `r_a = J_{T_a} u_a`, the leaf has the literal size of
its word. -/
theorem dec_input (hC : RowCert M Dt lay φ nL) {y : ℕ × ℕ × List ℕ} (hy : y ∈ lay.2.1) :
    s.rows y.1 = wsE (canonL ((litList φ y.2.2).map φ)) ∧
      s.mat A y.2.1 = fmul (M.r.osz (Gw (canonL ((litList φ y.2.2).map φ))))
        (wsE (canonL ((litList φ y.2.2).map φ))) 1 (JE (canonL ((litList φ y.2.2).map φ))) (s.mat A y.1) := by
  have hcodes : ((litList φ y.2.2).map φ).map mcode = y.2.2 := by
    rw [List.map_map]; exact litList_spec φ (hC.leafCodes y hy)
  obtain ⟨EJ, -⟩ := encOf_ev M hC.sizes lay.1.1 hC.eta_rows hC.eta_cols _ (carrier_map _)
  rw [hcodes] at EJ
  obtain ⟨G, hG, hv⟩ := extra_right hC.extra (hC.enc _ (mem_testReq_leaf hy)) (ev_mat (y.2.1) 0)
  obtain ⟨hn, hw⟩ := ev_mul_inv EJ (ev_mat y.1 0) (x := 0) (y := 0) (by simpa using hG)
  simp only [Prod.mk.injEq] at hw
  obtain ⟨hr, hc, rfl⟩ := hw
  refine ⟨hn.symm, ?_⟩
  dsimp only at hv
  rw [mat_eq_fbox (k := y.2.1) rfl rfl, hv, hr, hc, fbox_of_boxed (boxed_fmul _ _ _ _ _), hC.leafCols y hy]

/-- **The decoding slot is a left inverse of the encoding of the tested word** (clause (T)). -/
theorem decLeft (hC : RowCert M Dt lay φ nL) {w₀ : List (Λ ⊕ κ)} (hw₀ : w₀.map (mcode ∘ φ) = lay.2.2.1) :
    s.rows lay.1.2.1 = wsE (canonL (w₀.map φ)) ∧
      fmul (wsE (canonL (w₀.map φ))) (M.r.osz (Gw (canonL (w₀.map φ)))) (wsE (canonL (w₀.map φ)))
        (s.mat A lay.1.2.1) (JE (canonL (w₀.map φ))) = fid (wsE (canonL (w₀.map φ))) := by
  have hcodes : (w₀.map φ).map mcode = lay.2.2.1 := by rw [List.map_map]; exact hw₀
  obtain ⟨EJ, hlit⟩ := encOf_ev M hC.sizes lay.1.1 hC.eta_rows hC.eta_cols _ (carrier_map w₀)
  rw [hcodes] at EJ hlit
  obtain ⟨r, c, F, G, h1, h2, h3⟩ := hC.extra _ (hC.enc _ mem_testReq_dec)
  obtain ⟨hn, hw⟩ := ev_mul_inv (ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) lay.1.2.1 0) EJ
    (x := 0) (y := 0) (by simpa using h1)
  rw [mres_of_ev (ev_id _ 0)] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2 hw
  obtain ⟨rfl, rfl, rfl⟩ := hw
  obtain ⟨hr, -, rfl⟩ := h2
  rw [hlit] at hr
  refine ⟨hr.symm, ?_⟩
  rw [hlit, ← hr, hn, fbox_of_boxed (boxed_fmul _ _ _ _ _), fbox_of_boxed (boxed_fid _)] at h3
  exact h3

local notation "ws" => SymPlGH.Decision.Diagram.wsize nL
local notation "Lt" => letterOn (Λ ⊕ κ) nL
local notation "Ph" => LPh nL (PhysBase A lay nL φ)

/-- Every intertwiner requirement of the layout is among the extra identities of the shape. -/
theorem RowCert.intw (hC : RowCert M Dt lay φ nL) : ∀ e ∈ intwReq v lay, e ∈ s.extra :=
  fun e he => hC.enc e (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr he))))

/-- Under a row certificate, the size of the right-nested renamed letters of a word is the size of
    the word. -/
theorem wsE_canon (hC : RowCert M Dt lay φ nL) (W : Word (Λ ⊕ κ)) :
    SymPlGH.Decision.Diagram.wsize (nLe lay.1.2.2.2.2) (canonL ((wlistL W).map φ)) = ws W := by
  rw [← (wenc_carrier M (A := A) (s.mat A lay.1.1) _ (by rw [wlistL_canonL]; exact carrier_map _)).1,
    ← wlistL_wmap, wsize_canon_wlistL, wsize_wmap φ hC.hn]

/-- A state whose flat matrix is a sum of flat matrices of physical maps after leaves lies in the row
span. -/
theorem mem_rowSpan_of_sum {W : Word (Λ ⊕ κ)} {β : Type} (f : β → FM) :
    ∀ (l : List β), (∀ x ∈ l, ∃ (a : LeafIdx lay) (B : real Lt (leafWord φ a) ⟶ real Lt W), Ph B ∧
      toFM (leafMap φ A nL a ≫ B) = f x) → ∀ σ : 𝟙_ (Obj (fullOn (Λ ⊕ κ) nL)) ⟶ real Lt W,
      toFM σ = (l.map f).sum → σ ∈ RowSpan Ph (leafWord φ (lay := lay)) (leafMap φ A nL) W
  | [], _, σ, h => by
    have : σ = 0 := toFM_injective (by
      rw [h, show toFM (0 : 𝟙_ (Obj (fullOn (Λ ⊕ κ) nL)) ⟶ real Lt W) = 0 from (toFMLin _ _).map_zero]
      simp)
    rw [this]; exact Submodule.zero_mem _
  | x :: l, hl, σ, h => by
    obtain ⟨a, B, hB, hfx⟩ := hl x List.mem_cons_self
    have hrest := mem_rowSpan_of_sum f l (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      (σ - leafMap φ A nL a ≫ B) (by
        rw [show toFM (σ - leafMap φ A nL a ≫ B) = toFM σ - toFM (leafMap φ A nL a ≫ B) from
          (toFMLin _ _).map_sub _ _, h, hfx]
        simp)
    have hm : leafMap φ A nL a ≫ B ∈ RowSpan Ph (leafWord φ (lay := lay)) (leafMap φ A nL) W :=
      Submodule.subset_span ⟨a, B, hB, rfl⟩
    simpa using Submodule.add_mem _ hm hrest

/-- **A row of the layout places a state in the row span** (the row tests): if the left side of a listed row
evaluates to the flat matrix of a state on the word `W`, and every term `B u` of the row uses an image
from the word of its leaf to `W`, the state is a sum of physical maps after leaves. -/
theorem row_mem (hC : RowCert M Dt lay φ nL) {r : List MTok × List (ℕ × ℕ)} (hr : r ∈ lay.2.2.2.2.2)
    {W : Word (Λ ⊕ κ)}
    (hterm : ∀ t ∈ r.2, ∃ y ∈ lay.2.1, y.1 = t.2 ∧ ∃ g ∈ lay.2.2.2.2.1, g.2.1 = t.1 ∧ g.2.2.1 = y.2.2 ∧
      (wlistL W).map (mcode ∘ φ) = g.2.2.2)
    {σ : 𝟙_ (Obj (fullOn (Λ ⊕ κ) nL)) ⟶ real Lt W} (hσ : Ev (s.mat A) s.rows s.cols r.1 (ws W, 1, toFM σ)) :
    σ ∈ RowSpan Ph (leafWord φ (lay := lay)) (leafMap φ A nL) W := by
  have hmem : (r.1, sumForm r.2) ∈ s.extra := hC.rows _ (List.mem_map.2 ⟨r, hr, rfl⟩)
  -- sizes of the terms
  have hsz : ∀ t ∈ r.2, s.rows t.1 = ws W ∧ s.rows t.2 = s.cols t.1 ∧ s.cols t.2 = 1 ∧
      ∃ y ∈ lay.2.1, y.1 = t.2 ∧ ∃ g ∈ lay.2.2.2.2.1, g.2.1 = t.1 ∧ g.2.2.1 = y.2.2 ∧
        (wlistL W).map (mcode ∘ φ) = g.2.2.2 := by
    intro t ht
    obtain ⟨y, hy, hyt, g, hg, hgt, hg1, hg2⟩ := hterm t ht
    obtain ⟨e, he, he1, he2, he3⟩ := hC.cat g hg
    have hx : ((litList φ y.2.2).map φ).map mcode = g.2.2.1 := by
      rw [List.map_map, hg1]; exact litList_spec φ (hC.leafCodes y hy)
    have hy' : ((wlistL W).map φ).map mcode = g.2.2.2 := by rw [List.map_map]; exact hg2
    obtain ⟨-, -, hrw, hcl, -⟩ := image_intw M hC.extra hC.datum hC.checks hC.sizes hC.eta_rows hC.eta_cols
      hC.intw hg he he1 he2 he3 hx hy' (carrier_map _) (carrier_map _)
    obtain ⟨hi1, -⟩ := dec_input hC hy
    rw [hgt] at hrw hcl
    refine ⟨hrw.trans (wsE_canon hC W), ?_, ?_, y, hy, hyt, g, hg, hgt, hg1, hg2⟩
    · rw [← hyt, hi1, hcl]
    · rw [← hyt]; exact hC.leafCols y hy
  set f : ℕ × ℕ → FM := fun t => fmul (ws W) (s.cols t.1) 1 (s.mat A t.1) (s.mat A t.2) with hf
  have hT : ∀ t ∈ r.2, Ev (s.mat A) s.rows s.cols [(0, t.1, 0), (0, t.2, 0), (2, 0, 0)] (ws W, 1, f t) := by
    intro t ht
    obtain ⟨h1, h2, h3, -⟩ := hsz t ht
    exact ev_mul (ev_sizes (ev_mat t.1 0) h1 rfl) (ev_sizes (ev_mat t.2 0) h2 h3) 0 0
  have hne : r.2 ≠ [] := by
    intro h0
    obtain ⟨_, _, _, _, -, h2, -⟩ := hC.extra _ hmem
    rw [h0] at h2
    simp [sumForm, sumTerms, mres] at h2
  have hR := ev_sumTerms (fun t : ℕ × ℕ => [(0, t.1, 0), (0, t.2, 0), (2, 0, 0)]) f hne hT
    (fun t _ => boxed_fmul _ _ _ _ _)
  obtain ⟨-, -, hv⟩ := extra_of_ev hC.extra hmem hσ (by simpa [sumForm, List.map_map] using hR)
  have hbσ : Boxed (ws W) 1 (toFM σ) := by
    have := boxed_toFM σ
    rwa [osize_real, osize_unit] at this
  have hbs : Boxed (ws W) 1 ((r.2.map f).sum) := by
    clear hv hR hσ hmem
    induction r.2 with
    | nil => exact boxed_zero _ _
    | cons x l ih => simpa using (boxed_fmul _ _ _ _ _).add ih
  rw [fbox_of_boxed hbσ, fbox_of_boxed hbs] at hv
  refine mem_rowSpan_of_sum f r.2 (fun t ht => ?_) σ hv
  obtain ⟨-, h2, h3, y, hy, hyt, g, hg, hgt, hg1, hg2⟩ := hsz t ht
  refine ⟨⟨y, hy⟩, ofFMOn (s.mat A t.1), ?_, ?_⟩
  · refine LitGen.base ⟨g, hg, Or.inl ⟨?_, hg2, ?_⟩⟩
    · rw [leafWord, wlistL_canonL, hg1]; exact litList_spec φ (hC.leafCodes y hy)
    · rw [toFM_ofFMOn, osize_real, osize_real, hgt]
  · obtain ⟨hi1, -⟩ := dec_input hC hy
    have hTa : ws (leafWord φ (⟨y, hy⟩ : LeafIdx lay)) = s.cols t.1 := by
      rw [leafWord, ← wsE_canon hC, wlistL_canonL, ← hi1, hyt, h2]
    rw [toFM_comp, leafMap, toFM_ofFMOn, toFM_ofFMOn, osize_real, osize_real, osize_unit, fmul_fbox_left,
      fmul_fbox_right, hTa, hyt]

end Proofs

end SymPlGH.Decision.Compile.Bal.RowsCert
