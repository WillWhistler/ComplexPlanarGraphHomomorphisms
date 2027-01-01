module

public import SymPlGH.Paper.Section15StepsTransportAlong
public import SymPlGH.Evaluation.Odd.Record.SameTransportPiece
public import SymPlGH.Evaluation.Odd.Record.HullMarginals
public import SymPlGH.Evaluation.Odd.Record.LetterAtoms
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsTransport
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDiagNeutral

/-!
# Lemma 15.75 ((T2) transport along a string): realisability, numbers, numbered summands, carried coordinates

Let `e T₁ = T₁ k ≠ 0` along a string `T₁` of pieces (`W.trm rd e Lw = some k`), with the transport
`tp = tp_{T₁}` of Lemma 15.75 and its inverse `τ`, the transport along the dual direction
(`transport_along_string`).

* `tpAlong_realisable`: the transport of a realisable map at `e` (the span of the actual neutral diagrams
  cut by `e`) is realisable at `k`, and the transport along the dual direction carries the realisable maps
  at `k` to realisable maps at `e`.
* `tpAlong_number`: **the transport keeps the numbers**: a map of the lifts from the unit to itself at
  `e` is `λ e` exactly when its transport is `λ k`; with signed coordinates at `e` every such map is a
  number `λ e`, and its transport is `λ k`.
* `tpAlong_passed_unchanged`: a map from the unit into a word of lifts that every letter passes
  unchanged, `R (p ⊗ 1) = 1 ⊗ p`, is carried from its cut by `e` to its cut by `k`; so are the products
  `p ⊗ p'` of two of them over the base algebra. For the numbered summands `p_i` of the lift of the
  algebra of grade zero this is the clause *keeps the numbered summands*.
* `carriedReading`, `carriedReading_laws`: **the coordinates at `e`, carried along `T₁`, are signed
  coordinates at `k`**: reading a map `f` at `k` as the matrix of `τ f` at `e` satisfies all the laws
  of signed coordinates at `k` (a faithful even `*`-functor, monoidal, reading the products, units and
  crossings of the lifts as the matrix ones, with the same twists); `carriedReading_omega` is the rule
  `ω_k(f) = ω_e(τ f)` and `carriedReading_tp` its form `ω_k(tp g) = ω_e(g)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteSwap siteMul siteUnit parityOp)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- The transport along the dual direction respects the casts of the words. -/
theorem transportPath_heq (Ch : W.LocalCharts rd) (Lw : List (Fin p)) {V₁ V₂ V₁' V₂' : List W.T}
    (h1 : V₁ = V₂) (h2 : V₁' = V₂') {f : R.OMap (W.wword V₁) (W.wword V₁')} {g : R.OMap (W.wword V₂) (W.wword V₂')}
    (h : HEq f g) : HEq (W.transportPath Ch Lw f) (W.transportPath Ch Lw g) := by
  subst h1 h2
  cases eq_of_heq h
  rfl

theorem neutralAt_ocut_atom (hW : W.Laws) (k : W.Atom) {U U' : List W.T} {S : R.OMap (W.wword U) (W.wword U')}
    (hS : W.NeutralMap S) : W.NeutralAt k (ocut R k.1 S) :=
  ⟨neutralMap_ocut hW k.2.1 hS, ocut_ocut_atom k S⟩

section Core

variable {Ch : W.LocalCharts rd} (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
  (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a)

include hCh hW snake hR hrd hri hra

/-- **(T2): the transport of a realisable map is realisable.** The realisable maps at a cut are the span
of the actual neutral diagrams cut there; the transport carries those at `e` into those at `k`, and the
transport along the dual direction those at `k` into those at `e`. -/
theorem tpAlong_realisable {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q} (hA : W.Actual CL X Ch)
    {Lw : List (Fin p)} {e k : W.Atom} (hek : W.trm rd e Lw = some k) {U U' : List W.T} :
    (∀ g ∈ W.actSpan CL X e.1 U U', tpAlong Ch Lw g ∈ W.actSpan CL X k.1 U U') ∧
    (∀ f ∈ W.actSpan CL X k.1 U U', W.transportPath Ch Lw f ∈ W.actSpan CL X e.1 U U') := by
  obtain ⟨hEq, -, hBack, -⟩ := transport_along_string_core hCh hW snake hR hrd hri hra hek
  refine ⟨fun g hg => transportPathInv_mem_actSpan hA hW hrd hra Lw hek ?_ hg,
    fun f hf => transportPath_mem_actSpan hA hW hrd hra Lw hek ?_ hf⟩
  · rintro _ ⟨hN, T, -, -, rfl⟩
    exact (hEq _ ⟨hN, ocut_ocut_atom e T⟩).1.1
  · rintro _ ⟨hN, T, -, -, rfl⟩
    exact (hBack _ ⟨hN, ocut_ocut_atom k T⟩).1.1

/-- **(T2): the transport respects composition, adjoints and products over the base algebra, and keeps
the passages of two lifts**: for maps `g`, `g'` of the lifts at `e`, `tp(g' g) = tp(g') tp(g)`,
`tp(g^*) = tp(g)^*`, `tp(g ⊗ g') = tp(g) ⊗ tp(g')`, and the crossing of two lifts, cut by `e`, goes to the
crossing cut by `k`. -/
theorem tpAlong_laws {Lw : List (Fin p)} {e k : W.Atom} (hek : W.trm rd e Lw = some k) :
    (∀ {U U' U'' : List W.T} (g : R.OMap (W.wword U) (W.wword U')) (g' : R.OMap (W.wword U') (W.wword U'')),
      W.NeutralAt e g → W.NeutralAt e g' →
      tpAlong Ch Lw (ocomp laws g' g) = ocomp laws (tpAlong Ch Lw g') (tpAlong Ch Lw g)) ∧
    (∀ {U U' : List W.T} (g : R.OMap (W.wword U) (W.wword U')), W.NeutralAt e g →
      tpAlong Ch Lw (oadj laws g) = oadj laws (tpAlong Ch Lw g)) ∧
    (∀ {U U' V V' : List W.T} (g : R.OMap (W.wword U) (W.wword U')) (g' : R.OMap (W.wword V) (W.wword V')),
      W.NeutralAt e g → W.NeutralAt e g' →
      tpAlong Ch Lw (ocast R (W.wword_append U V).symm (W.wword_append U' V').symm (otensor laws g g')) =
        ocast R (W.wword_append U V).symm (W.wword_append U' V').symm
          (otensor laws (tpAlong Ch Lw g) (tpAlong Ch Lw g'))) ∧
    (∀ t t' : W.T, tpAlong Ch Lw (ocut R e.1 (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.cross t t'))) =
      ocut R k.1 (ocast R (wword_pair t t').symm (wword_pair t' t).symm (W.cross t t'))) := by
  obtain ⟨hEq, hBij, hBack, hComp, hAdj, hTen, hLift⟩ := transport_along_string_core hCh hW snake hR hrd hri hra hek
  have hk : ∀ {U U' : List W.T} (g : R.OMap (W.wword U) (W.wword U')), W.NeutralAt e g →
      W.NeutralAt k (tpAlong Ch Lw g) := fun g hg => (hEq g hg).1
  refine ⟨fun g g' hg hg' => ?_, fun g hg => ?_, fun g g' hg hg' => ?_, fun t t' => ?_⟩
  · have hc : W.NeutralAt k (ocomp laws (tpAlong Ch Lw g') (tpAlong Ch Lw g)) :=
      ⟨neutralMap_ocomp hW (hk g hg).1 (hk g' hg').1, (ocomp_ocut_right laws k.2.1.1 _ _ (hk g' hg').1.1.1
        (hk g' hg').1.1.2.1).symm.trans (congrArg (ocomp laws (tpAlong Ch Lw g')) (hk g hg).2)⟩
    rw [← (hBack _ hc).2.1, hComp _ _ (hk g hg) (hk g' hg'), hBij g hg, hBij g' hg']
  · have hc := LocalCharts.neutralAt_oadj hW (hk g hg)
    rw [← (hBack _ hc).2.1, hAdj _ (hk g hg), hBij g hg]
  · have hc := LocalCharts.neutralAt_otensor hW (hk g hg) (hk g' hg')
    rw [← (hBack _ hc).2.1, hTen _ _ (hk g hg) (hk g' hg'), hBij g hg, hBij g' hg']
  · exact (hLift _ (neutralMap_cross hW t t') (fun c => letterPasses_cross hW c t t')).2

/-- **(T2): the transport keeps the numbers.** For a map `g` of the lifts from the unit to itself at
`e`, `g = λ e` exactly when `tp(g) = λ k`; and when signed coordinates are fixed at `e`, `g` is such a
number `λ e`, with the transport `λ k`. -/
theorem tpAlong_number {Lw : List (Fin p)} {e k : W.Atom} (hek : W.trm rd e Lw = some k)
    {g : R.OMap [] []} (hg : W.NeutralAt e (U := []) (U' := []) g) :
    (∀ lam : L.K, g = lam • ocut R e.1 (oid laws []) ↔ tpAlong Ch Lw (U := []) (U' := []) g = lam • ocut R k.1 (oid laws [])) ∧
    ∀ {ty : Fin p → W.T} {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2} {ρ : W.AtomReading ty sp par e}, ρ.Laws →
      ∃ lam : L.K, g = lam • ocut R e.1 (oid laws []) ∧
        tpAlong Ch Lw (U := []) (U' := []) g = lam • ocut R k.1 (oid laws []) := by
  obtain ⟨hEq, hBij, -, -, -, -, hLift⟩ := transport_along_string_core hCh hW snake hR hrd hri hra hek
  have hid := hLift (U := []) (U' := []) (W.projWord []) (neutralMap_projWord hW [])
    (fun c => letterPasses_projWord hW c [])
  have iff : ∀ lam : L.K, g = lam • ocut R e.1 (oid laws []) ↔
      tpAlong Ch Lw (U := []) (U' := []) g = lam • ocut R k.1 (oid laws []) := by
    intro lam
    constructor
    · rintro rfl
      show tpAlong Ch Lw (U := []) (U' := []) (lam • ocut R e.1 (W.projWord [])) = lam • ocut R k.1 (W.projWord [])
      rw [tpAlong, transportPathInv_smul, ← tpAlong, hid.2]
    · intro h
      rw [← hBij (U := []) (U' := []) g hg, h]
      show W.transportPath Ch Lw (U := []) (U' := []) (lam • ocut R k.1 (W.projWord [])) = lam • ocut R e.1 (W.projWord [])
      rw [transportPath_smul, hid.1]
  refine ⟨iff, fun {ty sp par ρ} hρ => ?_⟩
  obtain ⟨lam, hlam⟩ := exists_eq_smul_ocut_oid hW hρ hg
  exact ⟨lam, hlam, (iff lam).1 hlam⟩

/-- **(T2): maps passed unchanged by every letter are kept.** Let `P` be a map from the unit into a
word of lifts, a map of the lifts that every letter passes unchanged, `R (P ⊗ 1) = (1 ⊗ P)` (the
equation `R_{B,T}(p_i ⊗ 1) = 1 ⊗ p_i` of the numbered summands). The transport carries the cut of `P` by
`e` to its cut by `k`, and the transport along the dual direction carries it back; the same holds for
the product `P ⊗ P'` of two such maps (the part of the lift of `B ⊗ B` at two numbered summands). -/
theorem tpAlong_passed_unchanged {Lw : List (Fin p)} {e k : W.Atom} (hek : W.trm rd e Lw = some k)
    {U V : List W.T} {P : R.OMap [] (W.wword U)} {P' : R.OMap [] (W.wword V)}
    (hP : W.NeutralMap (U := []) P) (pP : ∀ c, W.LetterPasses (V := []) c P)
    (hP' : W.NeutralMap (U := []) P') (pP' : ∀ c, W.LetterPasses (V := []) c P') :
    (tpAlong Ch Lw (U := []) (ocut R e.1 P) = ocut R k.1 P ∧
      W.transportPath Ch Lw (U := []) (ocut R k.1 P) = ocut R e.1 P) ∧
    (tpAlong Ch Lw (ocut R e.1 (ocast R (W.wword_append [] []).symm (W.wword_append U V).symm (otensor laws P P'))) =
        ocut R k.1 (ocast R (W.wword_append [] []).symm (W.wword_append U V).symm (otensor laws P P')) ∧
      W.transportPath Ch Lw
          (ocut R k.1 (ocast R (W.wword_append [] []).symm (W.wword_append U V).symm (otensor laws P P'))) =
        ocut R e.1 (ocast R (W.wword_append [] []).symm (W.wword_append U V).symm (otensor laws P P'))) := by
  obtain ⟨-, -, -, -, -, -, hLift⟩ := transport_along_string_core hCh hW snake hR hrd hri hra hek
  have h1 := hLift (U := []) P hP pP
  have h2 := hLift (U := [] ++ []) _ (neutralMap_otensor hW hP hP')
    (fun c => letterPasses_otensor hW c hP.1 hP'.1 (pP c) (pP' c))
  exact ⟨⟨h1.2, h1.1⟩, ⟨h2.2, h2.1⟩⟩

/-! ### The carried coordinates -/

omit hCh hW snake hR hrd hri hra in
variable (Ch) in
/-- **The coordinates carried from `e` along `T₁`**: a map `f` at `k` is read as the matrix at `e` of
`τ f`, its transport along the dual direction (the complex reading of the transport, through the
matrix units). -/
def carriedReading {ty : Fin p → W.T} {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2} (Lw : List (Fin p))
    {e : W.Atom} (ρ : W.AtomReading ty sp par e) (k : W.Atom) : W.AtomReading ty sp par k where
  twist := ρ.twist
  omega U V := (ρ.omega U V).comp (cplxLin (W.transportPathL Ch Lw (U.map ty) (V.map ty)))

omit hCh hW snake hR hrd hri hra in
/-- **The rule of the carried coordinates**: `ω_k(f) = ω_e(τ f)`. -/
theorem carriedReading_omega {ty : Fin p → W.T} {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2} (Lw : List (Fin p))
    {e : W.Atom} (ρ : W.AtomReading ty sp par e) (k : W.Atom) {U V : List (Fin p)}
    (f : R.OMap (W.wword (U.map ty)) (W.wword (V.map ty))) :
    (carriedReading Ch Lw ρ k).omega U V (cplx f) = ρ.omega U V (cplx (W.transportPath Ch Lw f)) := by
  show ρ.omega U V (cplxLin (W.transportPathL Ch Lw (U.map ty) (V.map ty)) (f.map L.complexEmbedding)) = _
  rw [cplxLin_map]
  rfl

/-- **In the carried coordinates the transport of `g` has the matrix of `g`**: `ω_k(tp g) = ω_e(g)`. -/
theorem carriedReading_tp {ty : Fin p → W.T} {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2} {Lw : List (Fin p)}
    {e k : W.Atom} (hek : W.trm rd e Lw = some k) (ρ : W.AtomReading ty sp par e) {U V : List (Fin p)}
    {g : R.OMap (W.wword (U.map ty)) (W.wword (V.map ty))} (hg : W.NeutralAt e g) :
    (carriedReading Ch Lw ρ k).omega U V (cplx (tpAlong Ch Lw g)) = ρ.omega U V (cplx g) := by
  obtain ⟨-, hBij, -⟩ := transport_along_string_core hCh hW snake hR hrd hri hra hek
  rw [carriedReading_omega, hBij g hg]

/-- **(T2): the coordinates at `e`, carried along `T₁`, are signed coordinates at `k`**: the carried
reading satisfies the laws of a reading at `k`, with the twists of the reading at `e`. -/
theorem carriedReading_laws {ty : Fin p → W.T} {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2} {Lw : List (Fin p)}
    {e k : W.Atom} (hek : W.trm rd e Lw = some k) {ρ : W.AtomReading ty sp par e} (hρ : ρ.Laws) :
    (carriedReading Ch Lw ρ k).Laws := by
  classical
  obtain ⟨-, -, hBack, hComp, hAdj, hTen, hLift⟩ := transport_along_string_core hCh hW snake hR hrd hri hra hek
  have lift : ∀ {U U' : List W.T} (S : R.OMap (W.wword U) (W.wword U')), W.NeutralMap S →
      (∀ c, W.LetterPasses c S) → W.transportPath Ch Lw (ocut R k.1 S) = ocut R e.1 S :=
    fun S hS pS => (hLift S hS pS).1
  have hNe : ∀ {U U' : List W.T} (f : R.OMap (W.wword U) (W.wword U')), W.NeutralAt k f →
      W.NeutralAt e (W.transportPath Ch Lw f) := fun f hf => (hBack f hf).1
  refine
    { spin_eq := hρ.spin_eq
      twist_sq := fun a => ?_
      twist_le := hρ.twist_le
      parity_eq := hρ.parity_eq
      omega_comp := fun f g hf hg => ?_
      omega_id := fun U => ?_
      omega_tensor := fun f g hf hg => ?_
      omega_adj := fun f hf => ?_
      omega_mul := fun a => ?_
      omega_unit := fun a => ?_
      omega_cross := fun a c => ?_
      omega_even := fun f hf => ?_
      omega_faithful := fun s z hs h0 => ?_ }
  · have hl := lift (U := []) (U' := []) (W.loop (ty a)) (neutralMap_loop hW (ty a))
      (fun c => letterPasses_loop hW (ty a) c)
    have hi := lift (U := []) (U' := []) (W.projWord []) (neutralMap_projWord hW [])
      (fun c => letterPasses_projWord hW c [])
    have hlk : W.NeutralAt k (U := []) (U' := []) (ocut R k.1 (W.loop (ty a))) :=
      neutralAt_ocut_atom hW k (neutralMap_loop hW (ty a))
    have hik : W.NeutralAt k (U := []) (U' := []) (ocut R k.1 (W.projWord [])) :=
      neutralAt_ocut_atom hW k (neutralMap_projWord hW [])
    have e1 := (hBack _ hlk).2.1
    have e2 := (hBack _ hik).2.1
    show ocut R k.1 (W.loop (ty a)) = ((ρ.twist a : L.K) ^ 2) • ocut R k.1 (W.projWord [])
    have := hρ.twist_sq a
    replace this : (ocut R e.1 (W.loop (ty a)) : R.OMap (W.wword ([] : List W.T)) (W.wword ([] : List W.T))) =
        ((ρ.twist a : L.K) ^ 2) • ocut R e.1 (W.projWord []) := this
    refine e1.symm.trans ?_
    rw [hl, this, tpAlong, transportPathInv_smul, ← tpAlong, ← hi, e2]
  · rw [carriedReading_omega, carriedReading_omega, carriedReading_omega, hComp f g hf hg]
    exact hρ.omega_comp _ _ (hNe f hf) (hNe g hg)
  · rw [carriedReading_omega, lift _ (neutralMap_projWord hW _) (fun c => letterPasses_projWord hW c _)]
    exact hρ.omega_id U
  · rename_i U V U' V'
    rw [carriedReading_omega, carriedReading_omega, carriedReading_omega]
    have key : W.transportPath Ch Lw (ocast R (W.wword_map_append_ty ty U U').symm
        (W.wword_map_append_ty ty V V').symm (otensor laws f g)) =
        ocast R (W.wword_map_append_ty ty U U').symm (W.wword_map_append_ty ty V V').symm
          (otensor laws (W.transportPath Ch Lw f) (W.transportPath Ch Lw g)) := by
      apply eq_of_heq
      refine (transportPath_heq Ch Lw (List.map_append ..) (List.map_append ..)
        ((heq_ocast _ _ _).trans (heq_ocast (W.wword_append (U.map ty) (U'.map ty)).symm
          (W.wword_append (V.map ty) (V'.map ty)).symm _).symm)).trans ?_
      rw [hTen f g hf hg]
      exact (heq_ocast _ _ _).trans (heq_ocast _ _ _).symm
    rw [key]
    exact hρ.omega_tensor _ _ (hNe f hf) (hNe g hg)
  · rw [carriedReading_omega, carriedReading_omega, hAdj f hf]
    exact hρ.omega_adj _ (hNe f hf)
  · rw [carriedReading_omega, lift _ (neutralMap_mul hW (ty a)) (fun c => letterPasses_mul hW c (ty a))]
    exact hρ.omega_mul a
  · rw [carriedReading_omega, lift _ (neutralMap_unit hW (ty a)) (fun c => letterPasses_unit hW c (ty a))]
    exact hρ.omega_unit a
  · rw [carriedReading_omega,
      lift _ (neutralMap_cross hW (ty a) (ty c)) (fun b => letterPasses_cross hW b (ty a) (ty c))]
    exact hρ.omega_cross a c
  · rw [carriedReading_omega]
    exact hρ.omega_even _ (hNe f hf)
  · rename_i U V
    have hinj : Set.InjOn (W.transportPath Ch Lw) (↑s : Set (R.OMap (W.wword (U.map ty)) (W.wword (V.map ty)))) := by
      intro f hf g hg hfg
      rw [← (hBack f (hs f hf)).2.1, ← (hBack g (hs g hg)).2.1, hfg]
    have h1 : ∑ g ∈ s.image (W.transportPath Ch Lw), z (tpAlong Ch Lw g) • ρ.omega U V (cplx g) = 0 := by
      rw [Finset.sum_image hinj]
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [(hBack f (hs f hf)).2.1, carriedReading_omega]
    have h2 := hρ.omega_faithful _ _ (fun g hg => by
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
      exact hNe f (hs f hf)) h1
    rw [Finset.sum_image hinj] at h2
    have h3 := congrArg (cplxLin (W.transportPathInvL Ch Lw (U.map ty) (V.map ty))) h2
    rw [map_sum, map_zero] at h3
    refine Eq.trans ?_ h3
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [map_smul, (hBack f (hs f hf)).2.1]
    show _ = z f • cplxLin _ ((W.transportPath Ch Lw f).map L.complexEmbedding)
    rw [cplxLin_map]
    show _ = z f • cplx (tpAlong Ch Lw (W.transportPath Ch Lw f))
    rw [(hBack f (hs f hf)).2.1]

end Core

end SymPlGH.Paper.Section15Steps
