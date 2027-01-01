module

public import SymPlGH.Paper.Section15CutsPrintedTransport
public import SymPlGH.Paper.Section15StepsStringAlgebraWhole
public import SymPlGH.Paper.Section15StepsInsertion
public import SymPlGH.Evaluation.Odd.Record.Cut.CutPassExpands

/-!
# Lemmas 15.75 ((T2) transport along a string) and 15.76 ((T3) insertion) at the cuts of `𝒞`

Let `e T₁ = T₁ ẽ ≠ 0` for cuts `e ≤ k₀` and `ẽ ≤ k` of `𝒞` as in (T1) (`lemma_15_74_printedCut`), `T₁` a string
from the minimal realisable projection `k₀` to `k`. The cuts are sums of atoms of the scalars of the whole lifts, and
the string carries the atoms below `e` one to one onto the atoms below `ẽ` (`atoms_trm_printedCut`); the clauses of
(T2) and (T3) at `e` are those at the atoms below it.

* `lemma_15_75_T2a_printedCut`: **(T2a) at the cuts of `𝒞`**: at every atom `α ≤ e`, reaching `α̃ ≤ ẽ`, the
  transport along `T₁` with its equation, its uniqueness and its inverse; and for every map `g` of the lifts cut by
  `e`, the transport `tp_{T₁}(g)` is a map of the lifts cut by `ẽ` with `R_{X′,T₁}(g ⊗ 1) = (1 ⊗ tp_{T₁}(g)) R_{X,T₁}`.
* `StringCoordinates`, `lemma_15_75_T2e_printedCut`: **(T2e) at the cuts of `𝒞`**: the signed coordinates at every
  atom below `e`, carried along `T₁` to the atom reached below `ẽ`, with the algebra of the string.
* `InsertionAt`, `lemma_15_76_printedCut`: **(T3) at the cuts of `𝒞`**: the matrix of an inserted system of arcs
  after `T₁`, at every atom below `e` and the atom reached below `ẽ`.

Paper: Lemmas 15.74, 15.76 and 15.76.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron WordSiteIdx sgn)
open SymPlGH.Paper.Section15 (PieceSupports)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {T : LiftTests R laws}

theorem neutralMap_finsum {ι : Type} (s : Finset ι) {U U' : List W.T} (f : ι → R.OMap (W.wword U) (W.wword U'))
    (h : ∀ i ∈ s, W.NeutralMap (f i)) : W.NeutralMap (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (W.neutralMap_zero (U := U) (U' := U'))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact W.neutralMap_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

section Atoms

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
  {Ch : W.LocalCharts rd} (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd)
  (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a)
  {Av : (R.Reg → L.K) → Prop} (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z)
  (hmul : ∀ x y, Av x → Av y → Av (R.prod x y)) (hAvS : ∀ z, Av z → W.Scalar z)
  {Q' Qr : Fin p → R.Reg → L.K} (hS : ∀ a, PieceSupports laws Av (rd a) (Q' a) (Qr a))
  (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
  {k₀ k : R.Reg → L.K} (hk₀ : R.MinimalAvail Av k₀) {U : List (Fin p)}
  (hU : PieceStringRuns laws Av rd k₀ U k) {e e' : R.Reg → L.K} (he : IsPrintedCutUnder W T k₀ e)
  (he' : IsPrintedCutUnder W T k e')
  (heq : ocut R e (readerWord laws rd U) = rcut laws e' (readerWord laws rd U))

include hCh hW snake hR hrd hri hra hAv hmul hAvS hS hreach hk₀ hU he he' heq in
/-- **The string carries the atoms below a cut of `𝒞` one to one onto the atoms below the cut reached**: for
`e T₁ = T₁ ẽ` with cuts `e ≤ k₀`, `ẽ ≤ k` of `𝒞`, every atom `α ≤ e` reaches exactly one atom along `T₁`, and it
lies below `ẽ`; every atom below `ẽ` is reached from an atom below `e`. -/
theorem atoms_trm_printedCut :
    (∀ α : W.Atom, R.prod α.1 e = α.1 → ∃! β : W.Atom, R.prod β.1 e' = β.1 ∧ W.trm rd α U = some β) ∧
    (∀ β : W.Atom, R.prod β.1 e' = β.1 → ∃ α : W.Atom, R.prod α.1 e = α.1 ∧ W.trm rd α U = some β) := by
  have hec : R.IsCentral e := he.1.1.1.1
  have he'c : R.IsCentral e' := he'.1.1.1.1
  constructor
  · intro α hα
    have hαk : R.prod k₀ α.1 = α.1 := by
      rw [prod_comm_of_central (hAv k₀ hk₀.1).1, ← hα, R.prod_assoc laws, prod_comm_of_central hec, he.2]
    obtain ⟨β, ht, -⟩ := trm_of_runsFrom hAv hmul hAvS hS hreach U k₀ hk₀ hU α hαk
    have hne := ocut_readerWord_ne_zero_of_trm hCh hW snake hR hrd hri hra α U β ht
    have hβ : R.prod β.1 e' = β.1 := by
      rcases atom_prod_cases β he'.1.1.1 he'.1.2.1 he'.1.2.2.1 with h | h
      · exact h
      · exfalso
        apply hne
        calc ocut R α.1 (readerWord laws rd U) = ocut R α.1 (ocut R e (readerWord laws rd U)) := by
              rw [ocut_ocut laws, hα]
          _ = rcut laws e' (rcut laws β.1 (readerWord laws rd U)) := by
              rw [heq, ← rcut_ocut laws α.2.1.1, W.trm_some rd α U β ht]
          _ = 0 := by rw [rcut_rcut β.2.1.1 he'c, h, rcut_zero_left]
    exact ⟨β, ⟨hβ, ht⟩, fun β' h' => Option.some.inj (h'.2.symm.trans ht)⟩
  · intro β hβ
    have hβk : R.prod k β.1 = β.1 := by
      have h1 : β.1 = R.prod e' β.1 := by rw [prod_comm_of_central he'c]; exact hβ.symm
      rw [h1, ← R.prod_assoc laws, he'.2]
    obtain ⟨α, hαk, ht⟩ := trm_reached_of_runsFrom hAv hmul hAvS hS hW hreach U k₀ hk₀ hU β hβk
    have hne := ocut_readerWord_ne_zero_of_trm hCh hW snake hR hrd hri hra α U β ht
    have heqα := W.trm_some rd α U β ht
    refine ⟨α, ?_, ht⟩
    rcases atom_prod_cases α he.1.1.1 he.1.2.1 he.1.2.2.1 with h | h0
    · exact h
    · exfalso
      apply hne
      calc ocut R α.1 (readerWord laws rd U) = rcut laws β.1 (readerWord laws rd U) := heqα
        _ = rcut laws β.1 (rcut laws e' (readerWord laws rd U)) := by
            rw [rcut_rcut he'c β.2.1.1, prod_comm_of_central he'c, hβ]
        _ = ocut R e (ocut R α.1 (readerWord laws rd U)) := by
            rw [← heq, rcut_ocut laws hec, heqα]
        _ = 0 := by rw [ocut_ocut laws, prod_comm_of_central hec, h0, ocut_zero_left]

variable [Fintype W.Atom]

include hCh hW snake hR hrd hri hra hAv hmul hAvS hS hreach hk₀ hU he he' heq in
/-- **Lemma 15.75 (T2a) at the cuts of `𝒞`.** Let `e T₁ = T₁ ẽ ≠ 0` for cuts `e ≤ k₀` and `ẽ ≤ k` of `𝒞`, `T₁` a
string from the minimal realisable projection `k₀` to `k`. At every atom `α ≤ e`, reaching the atom `α̃ ≤ ẽ` along
`T₁`, the transport along `T₁` has its equation, its uniqueness, its inverse along the dual direction and the laws of
(T2); and for every map `g` of the lifts from `X♮` to `X′♮` cut by `e`, the transport `tp_{T₁}(g)` is a map of the
lifts cut by `ẽ` with `R_{X′,T₁}(g ⊗ 1) = (1 ⊗ tp_{T₁}(g)) R_{X,T₁}`. -/
theorem lemma_15_75_T2a_printedCut :
    (∀ α : W.Atom, R.prod α.1 e = α.1 →
      ∃ β : W.Atom, R.prod β.1 e' = β.1 ∧ W.trm rd α U = some β ∧ TransportAlong Ch U α β) ∧
    ∀ {X X' : List W.T} (g : R.OMap (W.wword X) (W.wword X')), W.NeutralMap g → ocut R e g = g →
      W.NeutralMap (tpAlong Ch U g) ∧ ocut R e' (tpAlong Ch U g) = tpAlong Ch U g ∧
      ocomp laws (W.rpassWord rd U X') (otensor laws g (oid laws (U.map base))) =
        ocomp laws (otensor laws (oid laws (U.map base)) (tpAlong Ch U g)) (W.rpassWord rd U X) := by
  have hA := atoms_trm_printedCut hCh hW snake hR hrd hri hra hAv hmul hAvS hS hreach hk₀ hU he he' heq
  have hat : ∀ α : W.Atom, R.prod α.1 e = α.1 →
      ∃ β : W.Atom, R.prod β.1 e' = β.1 ∧ W.trm rd α U = some β ∧ TransportAlong Ch U α β := by
    intro α hα
    obtain ⟨β, ⟨hβ, ht⟩, -⟩ := hA.1 α hα
    exact ⟨β, hβ, ht, transport_along_string_core hCh hW snake hR hrd hri hra ht⟩
  refine ⟨hat, fun {X X'} g hg hge => ?_⟩
  classical
  have he'c : R.IsCentral e' := he'.1.1.1.1
  let S := atomsUnder W e
  have hsum : g = ∑ α ∈ S, ocut R α.1 g := by
    conv_lhs => rw [← hge, ← atomSum_atomsUnder he.1.1.1 he.1.2.1 he.1.2.2.1]
    rw [atomSum, ocut_finsum_left]
  have hlin : tpAlong Ch U g = ∑ α ∈ S, tpAlong Ch U (ocut R α.1 g) := by
    conv_lhs => rw [hsum]
    exact map_sum (W.transportPathInvL Ch U X X') _ _
  have hpart : ∀ α ∈ S, W.NeutralMap (tpAlong Ch U (ocut R α.1 g)) ∧
      ocut R e' (tpAlong Ch U (ocut R α.1 g)) = tpAlong Ch U (ocut R α.1 g) ∧
      ocomp laws (W.rpassWord rd U X') (otensor laws (ocut R α.1 g) (oid laws (U.map base))) =
        ocomp laws (otensor laws (oid laws (U.map base)) (tpAlong Ch U (ocut R α.1 g))) (W.rpassWord rd U X) := by
    intro α hαS
    obtain ⟨β, hβ, -, hT⟩ := hat α (mem_atomsUnder.1 hαS)
    have hα' : W.NeutralAt α (ocut R α.1 g) :=
      ⟨neutralMap_ocut hW α.2.1 hg, by rw [ocut_ocut laws, α.2.2.2.1]⟩
    obtain ⟨hk, hsq, -⟩ := hT.1 _ hα'
    refine ⟨hk.1, ?_, hsq⟩
    conv_lhs => rw [← hk.2]
    rw [ocut_ocut laws, prod_comm_of_central he'c, hβ, hk.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlin]
    exact neutralMap_finsum S _ fun α hα => (hpart α hα).1
  · rw [hlin, ocut_finsum_right]
    exact Finset.sum_congr rfl fun α hα => (hpart α hα).2.1
  · rw [hlin, otensor_sum_right, ocomp_sum_left]
    conv_lhs => rw [hsum]
    rw [otensor_sum_left, ocomp_sum_right]
    exact Finset.sum_congr rfl fun α hα => (hpart α hα).2.2

end Atoms

section Coordinates

variable {V : VerShared R laws} {base : Fin V.pieces → Fin R.letters} {rd : R.PieceReaders base}

/-- **The clauses of (T2e) at an atom `e`** along a string `U` from `e`, with the signed coordinates `ρ` at `e`
(`lemma_15_75_T2e`): the coordinates carried along the strings from `e` are signed coordinates at the atoms reached;
the chart `ch_U` is an isomorphism of algebras keeping inner products and adjoints, onto the operators of `e U`
commuting with the right action; in the coordinates at `e` its product is the graded tensor product of the algebras
of the letters; `ω_e(1 ⊗ X) = 1 ⊗ ω(X)` in the carried coordinates; and the closure of the letters of `T₁` from the
left is the partial trace over their factors. -/
def StringCoordinates (Ch : W.LocalCharts rd) (U : List (Fin V.pieces)) (e : W.Atom)
    (ρ : W.AtomReading Ch.ty V.spin V.parity e) : Prop :=
    (∀ {T₁ : List (Fin V.pieces)} {k₁ : W.Atom}, W.trm rd e T₁ = some k₁ → (carriedReading Ch T₁ ρ k₁).Laws) ∧
    (((∀ x ∈ stringSourceR Ch e U, W.act Ch U x ∈ stringTargetR laws rd e.1 U) ∧
      (∀ B ∈ stringTargetR laws rd e.1 U, ocut R e.1 (W.bend Ch U B) ∈ stringSourceR Ch e U ∧
        W.act Ch U (ocut R e.1 (W.bend Ch U B)) = B) ∧
      (∀ x ∈ stringSourceR Ch e U, ocut R e.1 (W.bend Ch U (W.act Ch U x)) = x)) ∧
    ocast R (W.wword_map_append_ty Ch.ty U U).symm rfl
      (ocut R e.1 (ocomp laws (oadj laws (W.pathChart Ch U))
        (ocomp laws (nestMul laws base U) (otensor laws (W.pathChart Ch U) (W.pathChart Ch U))))) =
      (Diag.wordMul (G := readingGens Ch.ty V.spin V.parity) U).phys e.1 ∧
    (∀ x ∈ stringSourceR Ch e U, ∀ y ∈ stringSourceR Ch e U,
      W.act Ch U (ocomp laws ((Diag.wordMul (G := readingGens Ch.ty V.spin V.parity) U).phys e.1)
        (ocast R (u' := W.wword (([] : List (Fin V.pieces)).map Ch.ty)) (by simp [wword])
          (W.wword_map_append_ty Ch.ty U U).symm (otensor laws x y))) =
        ocomp laws (W.act Ch U x) (W.act Ch U y)) ∧
    (ocut R e.1 (W.unitWord (U.map Ch.ty)) ∈ stringSourceR Ch e U ∧
      W.act Ch U (ocut R e.1 (W.unitWord (U.map Ch.ty))) = ocut R e.1 (readerWord laws rd U))) ∧
    ((∀ x ∈ stringSourceR Ch e U, ∀ y ∈ stringSourceR Ch e U,
      bendTrace laws (U.map base) (ocomp laws (oadj laws (W.act Ch U x)) (W.act Ch U y)) =
        ocomp laws (oadj laws x) y) ∧
      (∀ x ∈ stringSourceR Ch e U, W.stateAdj (U.map Ch.ty) x ∈ stringSourceR Ch e U ∧
        W.act Ch U (W.stateAdj (U.map Ch.ty) x) = oadj laws (W.act Ch U x)) ∧
      (∀ B ∈ stringTargetR laws rd e.1 U, oadj laws B ∈ stringTargetR laws rd e.1 U)) ∧
    ((∀ x ∈ stringSource Ch e U, W.act Ch U x ∈ stringTarget laws rd e.1 U) ∧
      (∀ B ∈ stringTarget laws rd e.1 U, ocut R e.1 (W.bend Ch U B) ∈ stringSource Ch e U ∧
        W.act Ch U (ocut R e.1 (W.bend Ch U B)) = B)) ∧
    ((∀ A B : SiteMatrix ℂ (pieceSites V.spin V.parity) [] U,
      opOf U (ρ.omega (U ++ U) U (cplx ((Diag.wordMul (G := readingGens Ch.ty V.spin V.parity) U).phys e.1)) *
        siteKron A B) = opOf U A * opOf U B) ∧
      Function.Bijective (opOf (spin := V.spin) (parity := V.parity) (𝕜 := ℂ) U)) ∧
    (∀ {T₁ M : List (Fin V.pieces)} {k₁ : W.Atom}, W.trm rd e T₁ = some k₁ →
      ∀ {b : R.OMap [] (W.wword (M.map Ch.ty))}, W.NeutralAt k₁ (U := []) b →
      tpAlong Ch T₁ (U := []) (W.transportPath Ch T₁ (U := []) b) = b ∧
      W.NeutralAt e (U := []) (W.placeMidP Ch.ty T₁ M [] (W.transportPath Ch T₁ (U := []) b)) ∧
      ocut R e.1 (W.act Ch (T₁ ++ M ++ []) (W.placeMidP Ch.ty T₁ M [] (W.transportPath Ch T₁ (U := []) b))) =
        ocut R e.1 (ocast R (by simp) (by simp)
          (otensor laws (otensor laws (readerWord laws rd T₁) (W.act Ch M b)) (readerWord laws rd []))) ∧
      ρ.op (T₁ ++ M ++ []) (W.placeMidP Ch.ty T₁ M [] (W.transportPath Ch T₁ (U := []) b)) =
        VerificationData.midOp T₁ [] M ((carriedReading Ch T₁ ρ k₁).op M b)) ∧
    (∀ {T₁ T' : List (Fin V.pieces)} {k₁ : W.Atom}, W.trm rd e T₁ = some k₁ →
      ∀ {x : R.OMap [] (W.wword (([] ++ T₁ ++ T').map Ch.ty))}, W.NeutralAt e (U := []) x →
      W.NeutralAt e (U := []) (W.midTraceP Ch.ty [] T₁ T' (ocut R e.1 (W.unitWord (T₁.map Ch.ty))) x) ∧
      (carriedReading Ch T₁ ρ k₁).op T'
          (tpAlong Ch T₁ (U := []) (W.midTraceP Ch.ty [] T₁ T' (ocut R e.1 (W.unitWord (T₁.map Ch.ty))) x)) =
        V.mptr [] T₁ T' (ρ.op ([] ++ T₁ ++ T') x)) 

/-- **The clauses of (T3) at an atom `e`** reaching `k` along `T₁ = Lw` (`insertion_arcs`): every word of lifts passes
the arcs `s` unchanged, and the matrix of `ins(X)` at `e` is `ϰ` times the matrix of `ω(X)` placed around the gap times
`1 ⊗ φφ^* ⊗ 1`. -/
def InsertionAt (Ch : W.LocalCharts rd) {M : List (Fin V.pieces)} (s : R.OMap [] (M.map base))
    (e k : W.Atom) (Lw Rw : List (Fin V.pieces)) (κ : L.K) (ρ : W.AtomReading Ch.ty V.spin V.parity e)
    (x : R.OMap [] (W.wword ((Lw ++ Rw).map Ch.ty))) : Prop :=
    (∀ U : List W.T, ocomp laws (W.rpassWord rd M U)
      (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) s)) = otensor laws s (W.projWord U)) ∧
    W.NeutralAt e (U := []) (W.stateMul _ (W.placeExtP Ch.ty Lw M Rw x)
      (W.placeMidP Ch.ty Lw M Rw (transportPath Ch Lw (U := []) (arcDensity W Ch s k κ)))) ∧
    ocut R e.1 (ocomp laws (insJ laws rd s Lw Rw)
        (ocomp laws (W.act Ch (Lw ++ Rw) x) (oadj laws (insJ laws rd s Lw Rw)))) =
      κ • ocut R e.1 (W.act Ch (Lw ++ M ++ Rw) (W.stateMul _ (W.placeExtP Ch.ty Lw M Rw x)
        (W.placeMidP Ch.ty Lw M Rw (transportPath Ch Lw (U := []) (arcDensity W Ch s k κ))))) ∧
    ρ.op (Lw ++ M ++ Rw) (W.stateMul _ (W.placeExtP Ch.ty Lw M Rw x)
        (W.placeMidP Ch.ty Lw M Rw (transportPath Ch Lw (U := []) (arcDensity W Ch s k κ)))) =
      VerificationData.gapOp Lw Rw M (ρ.op (Lw ++ Rw) x) 1 *
        VerificationData.midOp Lw Rw M ((carriedReading Ch Lw ρ k).op M (arcDensity W Ch s k κ)) 

variable {Ch : W.LocalCharts rd} (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake)
  (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
  (hra : ∀ a, oadj laws (rd a) = rd a)
  {Av : (R.Reg → L.K) → Prop} (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z)
  (hmul : ∀ x y, Av x → Av y → Av (R.prod x y)) (hAvS : ∀ z, Av z → W.Scalar z)
  {Q' Qr : Fin V.pieces → R.Reg → L.K} (hS : ∀ a, PieceSupports laws Av (rd a) (Q' a) (Qr a))
  (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
  {k₀ k : R.Reg → L.K} (hk₀ : R.MinimalAvail Av k₀) {U : List (Fin V.pieces)}
  (hU : PieceStringRuns laws Av rd k₀ U k) {e e' : R.Reg → L.K} (he : IsPrintedCutUnder W T k₀ e)
  (he' : IsPrintedCutUnder W T k e')
  (heq : ocut R e (readerWord laws rd U) = rcut laws e' (readerWord laws rd U))

include hCh hW snake hR hrd hri hra hAv hmul hAvS hS hreach hk₀ hU he he' heq in
/-- **Lemma 15.75 (T2e) at the cuts of `𝒞`.** Let `e T₁ = T₁ ẽ ≠ 0` for cuts `e ≤ k₀` and `ẽ ≤ k` of `𝒞`, `T₁` a
string from `k₀` to `k`. Every atom `α ≤ e` reaches along `T₁` an atom `α̃ ≤ ẽ`, every atom below `ẽ` is so reached,
and at every atom `α ≤ e`, for every string from `α` and every signed coordinates `ρ` at `α`, the clauses of (T2e)
hold (`StringCoordinates`): the coordinates at `α` carried along `T₁` are signed coordinates at `α̃`, the chart of the
string is an isomorphism of algebras keeping inner products and adjoints, its product in the coordinates is the graded
tensor product of the algebras of the letters, `ω_α(1 ⊗ X) = 1 ⊗ ω(X)`, and the closure of the letters of `T₁` from the
left is the partial trace over their factors. -/
theorem lemma_15_75_T2e_printedCut :
    (∀ α : W.Atom, R.prod α.1 e = α.1 → ∃! β : W.Atom, R.prod β.1 e' = β.1 ∧ W.trm rd α U = some β) ∧
    (∀ β : W.Atom, R.prod β.1 e' = β.1 → ∃ α : W.Atom, R.prod α.1 e = α.1 ∧ W.trm rd α U = some β) ∧
    ∀ α : W.Atom, R.prod α.1 e = α.1 → ∀ (U' : List (Fin V.pieces)) {β : W.Atom}, W.trm rd α U' = some β →
      ∀ {ρ : W.AtomReading Ch.ty V.spin V.parity α}, ρ.Laws → StringCoordinates Ch U' α ρ := by
  obtain ⟨h1, h2⟩ := atoms_trm_printedCut hCh hW snake hR hrd hri hra hAv hmul hAvS hS hreach hk₀ hU he he' heq
  exact ⟨h1, h2, fun α _ U' β ht ρ hρ => lemma_15_75_T2e hCh hW snake hR hrd hri hra U' ht hρ⟩

include hCh hW snake hR hrd hri hra hAv hmul hAvS hS hreach hk₀ hU he he' heq in
/-- **Lemma 15.76 ((T3) insertion) at the cuts of `𝒞`.** Let `e T₁ = T₁ ẽ ≠ 0` for cuts `e ≤ k₀` and `ẽ ≤ k` of `𝒞`,
`T₁` a string from `k₀` to `k`, and `arc` a nonzero product of labelled arcs on the points of `T_I`, fixed by the
projections of its pieces. Every atom `α ≤ e` reaches along `T₁` an atom `α̃ ≤ ẽ`, and at `α` (`InsertionAt`): every
word of lifts passes `arc` unchanged, and for every operator `X = ch(x)` of `T₁ T₂` with the vector `x` at `α`,
`ins(X) = J X J^*` is `ϰ` times the action of `ι x · (u ⊗ τ z ⊗ u)`, whose matrix at `α` is `ω(X)` placed around the
gap times `1 ⊗ φφ^* ⊗ 1`, `φφ^*` the matrix of the vector `z` of `E_arc = ϰ⁻¹ arc arc^*` at `α̃` in the coordinates
carried along `T₁`. -/
theorem lemma_15_76_printedCut_core {M : List (Fin V.pieces)} (hM : M ≠ []) {s : R.OMap [] (M.map base)}
    (hA : SymPlGH.Paper.OddWeight.ArcSystem W rd s) (hΘs : ocomp laws (readerWord laws rd M) s = s) :
    ∀ α : W.Atom, R.prod α.1 e = α.1 → ∃ β : W.Atom, R.prod β.1 e' = β.1 ∧ W.trm rd α U = some β ∧
      ∀ (Rw : List (Fin V.pieces)) {κ : L.K}, κ ≠ 0 → ∀ {ρ : W.AtomReading Ch.ty V.spin V.parity α}, ρ.Laws →
        ∀ {x : R.OMap [] (W.wword ((U ++ Rw).map Ch.ty))}, W.NeutralAt α (U := []) x →
          InsertionAt Ch s α β U Rw κ ρ x := by
  intro α hα
  obtain ⟨β, ⟨hβ, ht⟩, -⟩ :=
    (atoms_trm_printedCut hCh hW snake hR hrd hri hra hAv hmul hAvS hS hreach hk₀ hU he he' heq).1 α hα
  exact ⟨β, hβ, ht, fun Rw κ hκ ρ hρ x hx =>
    insertion_arcs hW hCh hR hrd hri hra snake hM hA hΘs ht hκ hρ hx⟩

end Coordinates

end SymPlGH.Paper.Section15Steps
