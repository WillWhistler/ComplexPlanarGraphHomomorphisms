module

public import SymPlGH.Evaluation.Ordinary.Palette.LineExtras
public import SymPlGH.Evaluation.Ordinary.ProbeKetBra
public import SymPlGH.Evaluation.Ordinary.ProbePinchNatural
public import SymPlGH.Evaluation.Ordinary.Record.LineOddClosed
public import SymPlGH.Evaluation.Ordinary.ProbeExchange
public import SymPlGH.Evaluation.Ordinary.Palette.PresentedExpand

@[expose] public section

attribute [local simp] Function.swap

/-!
# The aggregate probe passes the exchanges and the neutral blocks of the palette

Lemma 17.9 (the exchange `S_w` is the literal exchange on `V ⊗ L_w`, the equality of the two
neutral passages through it is the naturality of the exchange, and a whole block of fields passes the aggregate
precisely when its total transport in `Gamma_E` is trivial).
Each line state is a letter of a block for the aggregate probe (`lineProbeLetter`): the pair moves
the probe past it by its transport. The transports of two lines commute on the probe
(`oddProbeTransportsCommute_lift` with `lineTransport_commute_of_not_odd`), so the two product
states of an exchange of two lines are moved by the same transport and the rank-one exchange between
them is passed by the aggregate probe (`pinchPasses_swap`, from `projPasses_ketBra_of_moves`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Symmetric
open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter lineLetter_laws
  lineTransport lineProbeCharge lineProbeCharge_commute oddProbeTransportsCommute_lift lineLetterPass
  lineLetterPass_eq_even lineLetterPass_eq_odd lineLetterPass_eq_dual lineLetterPass_eq_vanish
  dualRep dualRep_live odd_dualRep probeTransport_empty_one)
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false


variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Fin q → Fin q → K}
  {L : OrdinaryLift fun x y => ι (M₀ x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The state of a line letter as a letter of a block for the aggregate probe** (Lemma 17.8). -/
def lineProbeLetter (ℓ : LineLetter L.period) :
    ProbeLetter (triangleDataOfLift L P.hdiag) (codePK (liftAtoms L P.frt)) (liftAtoms L P.frt) where
  word := palLineWord P ℓ
  state x := palLineState P ℓ x ()
  transport := lineTransport L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ
  moves := probeMoves_of_laws (liftAtoms_transpose L P.frt) _
    (lineLetter_laws L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ).2
    (lineLetter_laws L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ).1
  mem _ hX := probeTransport_mem (lineLetter_laws L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ).1
    (liftAtoms_transpose L P.frt) hX

/-- The transport of the line probe letter is an isometry for the lifted atoms. -/
theorem lineProbeLetter_iso (ℓ : LineLetter L.period) :
    ProbeIso (liftAtoms L P.frt) (lineProbeLetter P ℓ).transport :=
  probeIso_of_laws (lineLetter_laws L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ).1
    (liftAtoms_transpose L P.frt)

/-- **The transports of two lines commute on the aggregate probe** (Lemma 17.8). -/
theorem lineTransport_comm (ℓ ℓ' : LineLetter L.period) {X : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hX : X ∈ probeComm (liftAtoms L P.frt)) :
    (lineProbeLetter P ℓ).transport ((lineProbeLetter P ℓ').transport X) =
      (lineProbeLetter P ℓ').transport ((lineProbeLetter P ℓ).transport X) := by
  have h := lineProbeCharge_commute L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀
    (oddProbeTransportsCommute_lift L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀) ℓ ℓ'
  exact congrArg Subtype.val (LinearEquiv.congr_fun h ⟨X, hX⟩)

/-- The chart of a line letter is the line state of the palette. -/
theorem iotaL_line (m : LineLetter L.period) (z : Index (fun _ : Unit => L.order) (palLineWord P m))
    (pp : Fin 1) : iotaL P (some (CompiledLetter.line m.1 m.2)) z pp = palLineState P m z () := by
  change ∑ u : Unit, palLineState P (m.1, m.2) z u * (1 : ℂ) = _
  simp

/-- A sandwich of a column of states by one-dimensional indices is a rank-one map. -/
theorem rank1_sandwich {α β γ δ : Type} [Fintype γ] [Fintype δ] (A : Matrix α γ ℂ) (G : Matrix γ δ ℂ)
    (B : Matrix β δ ℂ) (a : α → ℂ) (b : β → ℂ) (hA : ∀ y p, A y p = a y) (hB : ∀ x p, B x p = b x)
    (hG : ∀ p p', G p p' = 1) (hγ : Fintype.card γ = 1) (hδ : Fintype.card δ = 1) :
    A * G * Bᴴ = Matrix.of fun y x => a y * star (b x) := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hA, hB, hG, Matrix.of_apply, mul_one,
    Finset.sum_const, Finset.card_univ, hγ, hδ, one_smul, ← Finset.sum_mul]

/-- A product of three matrices of ones with one-dimensional middle indices is one. -/
theorem ones_triple {α β γ δ : Type} [Fintype β] [Fintype γ] (A : Matrix β α ℂ) (H : Matrix β γ ℂ)
    (B : Matrix γ δ ℂ) (hA : ∀ i j, A i j = 1) (hH : ∀ i j, H i j = 1) (hB : ∀ i j, B i j = 1)
    (hβ : Fintype.card β = 1) (hγ : Fintype.card γ = 1) (p : α) (p' : δ) : (Aᴴ * H * B) p p' = 1 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hA, hH, hB, star_one, mul_one,
    Finset.sum_const, Finset.card_univ, hβ, hγ, one_smul]

/-- The matrix of the exchange of two lines: the rank-one map between the two product states. -/
theorem lineExtraMat_swap (ℓ ℓ' : LineLetter L.period) :
    lineExtraMat P words (LineExtra.swap ℓ ℓ') =
      Matrix.of fun y x => probeBlockState [lineProbeLetter P ℓ', lineProbeLetter P ℓ] y *
        star (probeBlockState [lineProbeLetter P ℓ, lineProbeLetter P ℓ'] x) := by
  refine rank1_sandwich _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨y₁, y₂, ⟨⟩⟩ ⟨p₁, p₂, ⟨⟩⟩
    change iotaL P (some (CompiledLetter.line ℓ'.1 ℓ'.2)) y₁ p₁ *
        (iotaL P (some (CompiledLetter.line ℓ.1 ℓ.2)) y₂ p₂ * (1 : Matrix Unit Unit ℂ) () ()) =
      palLineState P ℓ' y₁ () * (palLineState P ℓ y₂ () * 1)
    exact congrArg₂ (· * ·) (iotaL_line P ℓ' y₁ p₁)
      (congrArg₂ (· * ·) (iotaL_line P ℓ y₂ p₂) (Matrix.one_apply_eq ()))
  · rintro ⟨x₁, x₂, ⟨⟩⟩ ⟨p₁, p₂, ⟨⟩⟩
    change iotaL P (some (CompiledLetter.line ℓ.1 ℓ.2)) x₁ p₁ *
        (iotaL P (some (CompiledLetter.line ℓ'.1 ℓ'.2)) x₂ p₂ * (1 : Matrix Unit Unit ℂ) () ()) =
      palLineState P ℓ x₁ () * (palLineState P ℓ' x₂ () * 1)
    exact congrArg₂ (· * ·) (iotaL_line P ℓ x₁ p₁)
      (congrArg₂ (· * ·) (iotaL_line P ℓ' x₂ p₂) (Matrix.one_apply_eq ()))
  · intro p p'
    refine ones_triple _ _ _ ?_ ?_ ?_ rfl rfl p p'
    · rintro ⟨u₁, u₂, ⟨⟩⟩ ⟨i₁, i₂, ⟨⟩⟩
      change (1 : ℂ) * (1 * (1 : Matrix Unit Unit ℂ) () ()) = 1
      simp
    · intro i j
      change (1 : Matrix Unit Unit ℂ) () () = 1
      exact Matrix.one_apply_eq _
    · rintro ⟨u₁, u₂, ⟨⟩⟩ ⟨i₁, i₂, ⟨⟩⟩
      change (1 : ℂ) * (1 * (1 : Matrix Unit Unit ℂ) () ()) = 1
      simp
  · rfl
  · rfl

/-- **The aggregate probe passes the exchange of two lines** (Lemma 17.9). -/
theorem pinchPasses_swap (ℓ ℓ' : LineLetter L.period) :
    ProjPasses (triangleDataOfLift L P.hdiag) (codePK (liftAtoms L P.frt))
      (pinchChannel (liftAtoms L P.frt)) (lineExtraMat P words (LineExtra.swap ℓ ℓ')) := by
  rw [lineExtraMat_swap]
  have hT : ProbeIso (liftAtoms L P.frt)
      (probeBlockTransport [lineProbeLetter P ℓ, lineProbeLetter P ℓ']) :=
    (probeIso_id.comp (lineProbeLetter_iso P ℓ')).comp (lineProbeLetter_iso P ℓ)
  refine projPasses_ketBra_of_moves (pinchColumn_mem _) (pinch_natE L P.hdiag P.scale P.frt _)
    (probeMoves_congr (probe_block_moves [lineProbeLetter P ℓ', lineProbeLetter P ℓ]) ?_)
    (probe_block_moves [lineProbeLetter P ℓ, lineProbeLetter P ℓ']) hT
  intro X hX
  have h := lineTransport_comm P ℓ ℓ' hX
  exact h

section Exchange

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}

/-- **The commutation of the transport with the passage for every line letter on the strand** (for Lemma 17.16): the
transport of the state of a line letter commutes on the aggregate probe with the blocks of the passage of the pair
over a strand. -/
theorem lineTransport_passBlock_comm (Lf : OrdinaryLift fun x y => ι (M x y))
    (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1) (frt : OrdinaryFRT M) {N r₀ : ℕ}
    (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) (ℓ : LineLetter N)
    {Z : Matrix (Fin Lf.order) (Fin Lf.order) ℂ} (hZ : Z ∈ probeComm (liftAtoms Lf frt))
    (v v₀ : cI (triangleDataOfLift Lf hdiag) (codePK (liftAtoms Lf frt)) strand) :
    lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ (passBlock strand v v₀ Z) =
      passBlock strand v v₀ (lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ Z) := by
  by_cases hW : ∃ a, liftMoment Lf a ((ℓ.1 : ℕ) + N) ≠ 0
  · by_cases hd : Even ((ℓ.1 : ℕ) + N)
    · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_even Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW hd
      unfold lineTransport
      rw [e]
      exact strandComm_of_matrix (letter_transport_commutes_closed Lf hdiag scale frt
        (evenLineT_norm Lf hW) (evenLineT_placed Lf hdiag hd (by omega) hW)) hZ v v₀
    · have ho : Odd ((ℓ.1 : ℕ) + N) := Nat.not_even_iff_odd.mp hd
      have rays := oddRangeRays_lift Lf hdiag scale frt hr₀ hrh₀ hW₀
      by_cases hb : ℓ.2 = true
      · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_dual Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW hd hb
        unfold lineTransport
        rw [e]
        exact strandComm_of_matrix (dualLineT_transport_commutes_of_rays Lf hdiag scale frt hr₀
          (odd_dualRep Lf ho) hrh₀ hW₀ (dualRep_live Lf hW) rays) hZ v v₀
      · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_odd Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW hd
          (by simpa using hb)
        unfold lineTransport
        rw [e]
        exact strandComm_of_matrix (lineT_transport_commutes_of_rays Lf hdiag scale frt hr₀ ho hrh₀
          hW₀ hW rays) hZ v v₀
  · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_vanish Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ hW
    unfold lineTransport
    rw [e]
    change probeTransport _ _ _ = passBlock strand v v₀ (probeTransport _ _ _)
    rw [probeTransport_empty_one, probeTransport_empty_one]

variable {L : OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- The matrix of the exchange of a line past an odd strand: the exchange of the line state past the
pair, cut down by the range of the chart of the odd strand. -/
theorem lineExtraMat_exch (ℓ : LineLetter L.period) (o : Bool) :
    lineExtraMat P words (LineExtra.exch ℓ o) =
      Matrix.of fun z x => palLineState P ℓ z.2.1 () * star (palLineState P ℓ x.1 ()) *
        (iota P (some (CompiledLetter.odd o)) * (iota P (some (CompiledLetter.odd o)))ᴴ) z.1 x.2.1 := by
  ext ⟨p, z₂, u⟩ ⟨x₁, q, u'⟩
  have key : (expandGen P words (PalGen.role (.exch ℓ o) trivial)) (p, z₂, u) (x₁, q, u') =
      ∑ C, iota P (some (CompiledLetter.odd o)) p C * (palLineState P ℓ z₂ () * 1) *
        star (palLineState P ℓ x₁ () * (iota P (some (CompiledLetter.odd o)) q C * 1)) := by
    refine (congrArg (fun G => (chartL P words (roleWord (CompiledRole.output words (CompiledRole.exch ℓ o))) * G *
      (chartL P words (roleWord (CompiledRole.exch (W := W) ℓ o).input))ᴴ) (p, z₂, u) (x₁, q, u'))
      (read_exch P words ℓ o trivial)).trans ?_
    cases o
    · exact (expand_exch_entry (oddDualIso P.tri P.φ₀) (palLineState P ℓ) p z₂ u x₁ q u' _
        (fun C => rfl) _ rfl _ rfl _ (fun C => rfl)).symm
    · exact (expand_exch_entry (oddIso P.tri P.φ₀) (palLineState P ℓ) p z₂ u x₁ q u' _
        (fun C => rfl) _ rfl _ rfl _ (fun C => rfl)).symm
  refine key.trans ?_
  change _ = palLineState P ℓ z₂ () * star (palLineState P ℓ x₁ ()) *
    ∑ C, iota P (some (CompiledLetter.odd o)) p C * star (iota P (some (CompiledLetter.odd o)) q C)
  exact (Finset.sum_congr rfl fun C _ => by rw [star_mul', mul_one, mul_one]; ring).trans
    (Finset.mul_sum _ _ _).symm

/-- The range projection of the chart of an odd strand is passed by the aggregate probe. -/
theorem oddRange_pinchPasses (o : Bool) :
    ProjPasses (triangleDataOfLift L P.hdiag) (codePK (liftAtoms L P.frt)) (pinchChannel (liftAtoms L P.frt))
      (X := pair) (Y := pair)
      (iota P (some (CompiledLetter.odd o)) * (iota P (some (CompiledLetter.odd o)))ᴴ) := by
  have h := range_pinchPasses L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀
  cases o
  · have hr := pinchPasses_pairRotate (fun hg => lift_natR L P.hdiag P.scale P.frt hg)
      (pinch_idem L P.frt) (pinch_natE L P.hdiag P.scale P.frt pair) h
    have e : iota P (some (CompiledLetter.odd false)) * (iota P (some (CompiledLetter.odd false)))ᴴ =
        pairRotate (probeRefChart L P.hdiag P.r₀ * (probeRefChart L P.hdiag P.r₀)ᴴ) := by
      change oddDualIso P.tri P.φ₀ * (oddDualIso P.tri P.φ₀)ᴴ = _
      rw [oddDualIso_range]; rfl
    rw [e]
    exact hr
  · exact h

/-- **The aggregate probe passes the exchange of a line past an odd strand** (Lemma 17.9: the literal state exchange
through `X` or `Xᵛ`, natural for the strands of the pair). -/
theorem pinchPasses_exch (ℓ : LineLetter L.period) (o : Bool) :
    ProjPasses (triangleDataOfLift L P.hdiag) (codePK (liftAtoms L P.frt))
      (pinchChannel (liftAtoms L P.frt)) (lineExtraMat P words (LineExtra.exch ℓ o)) := by
  rw [lineExtraMat_exch]
  exact pinchPasses_exchange (pinch_natE L P.hdiag P.scale P.frt pair)
    (pinch_natE L P.hdiag P.scale P.frt _) (lineProbeLetter P ℓ).moves (lineProbeLetter_iso P ℓ)
    (fun Z hZ v v₀ => passBlock_pair_comm_probe (pinch_natE L P.hdiag P.scale P.frt strand)
      (fun Z' hZ' w w₀ => lineTransport_passBlock_comm L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ
        hZ' w w₀) hZ v v₀)
    (oddRange_pinchPasses P o)

end Exchange

end SymPlGH.Evaluation.Ordinary.Palette
