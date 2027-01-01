module

public import SymPlGH.Paper.OddMomentTranslations

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 17.8: the translation by a moment

For a moment vector, the state of a line letter `ℓ` on its group of colour wires, the translation
`trl_ℓ` is the probe charge `lineProbeCharge ℓ`, a linear bijection of the commutant `𝒜′` of the
grades (`probeComm`), acting as the transport `lineTransport ℓ`.

* `lineTransport_conjTranspose`: the transport preserves adjoints;
* `translation_by_moment`: Lemma 17.8 as printed. `trl_ℓ` is a linear bijection of `𝒜′` that
  preserves products, adjoints and the inner product of matrices, of finite order, with
  `trl_ℓ(I) = I`, such that the passage of two colour wires through the group moves
  `vec X ⊗ t` to `t ⊗ vec (trl_ℓ X)` for `X ∈ 𝒜′`; the translations commute with one another and
  generate a finite abelian group; and the passage of two colour wires through every group of
  colour and odd wires maps `vec(𝒜′)` beside the group onto the group beside `vec(𝒜′)`, its entries
  commuting with every translation.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary.TypedRecord (LineLetter lineTransport lineProbeGroup lineProbeCharge
  lineProbeCharge_apply lineLetter_laws lineLetterPass lineProbeCharge_isOfFinOrder lineProbeCharge_commute
  oddProbeTransportsCommute_lift lineProbeGroup_finite_lift)
open scoped Matrix Kronecker

section Transport

variable {n : ℕ} {C : CodeAtoms (Fin n)} {Y : Type} [Fintype Y] [DecidableEq Y]
  {c : Y × Fin n → Fin n × Y → ℂ} {t : Y → ℂ}

/-- **The transport preserves adjoints.** -/
theorem probeTransport_conjTranspose (hK : KrausProbeLaws C (cableBlock c t)) (X : Matrix (Fin n) (Fin n) ℂ) :
    probeTransport c t Xᴴ = (probeTransport c t X)ᴴ := by
  unfold probeTransport
  rw [show Xᴴᵀ = (Xᵀ)ᴴ by ext i j; simp, ← krausAct_conjTranspose hK]
  ext i j
  simp

end Transport

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M) {N r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)

/-- **The translation preserves adjoints.** -/
theorem lineTransport_conjTranspose (ℓ : LineLetter N) (X : Matrix (Fin L.order) (Fin L.order) ℂ) :
    lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ Xᴴ = (lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X)ᴴ :=
  probeTransport_conjTranspose (lineLetter_laws L hdiag scale frt hr₀ hrh₀ hW₀ ℓ).1 X

/-- **Lemma 17.8, translations by a moment.** For the moment vector `t` of every line letter `ℓ`, on
its group of colour wires, the translation `trl = lineProbeCharge ℓ` is a linear bijection of the
commutant `𝒜′ = probeComm` of the grades, acting as the transport `lineTransport ℓ`, that

* preserves products, adjoints and the inner product `Σ conj(X a b) Z a b` of matrices,
* has finite order, and `trl(I) = I`,
* satisfies `c (vec X ⊗ t) = t ⊗ vec (trl X)` for every `X ∈ 𝒜′`, where `c` is the passage of two
  colour wires through the group;

the translations commute with one another and generate a finite abelian group
(`lineProbeGroup`, the subgroup they generate); and for every group `ks` of colour wires and odd
wires the passage `c` of two colour wires through it maps `vec(𝒜′)` beside the group onto the group
beside `vec(𝒜′)`, and its entries, as operators on `𝒜′`, commute with every element of the group of
translations. -/
theorem translation_by_moment :
    (∀ ℓ : LineLetter N,
      (∀ X : probeComm (liftAtoms L frt),
        ((lineProbeCharge L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X : probeComm (liftAtoms L frt)) :
          Matrix (Fin L.order) (Fin L.order) ℂ) = lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X) ∧
      (∀ X ∈ probeComm (liftAtoms L frt), ∀ Z ∈ probeComm (liftAtoms L frt),
        lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ (X * Z) =
          lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X * lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ Z) ∧
      (∀ X : Matrix (Fin L.order) (Fin L.order) ℂ,
        lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ Xᴴ = (lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X)ᴴ) ∧
      (∀ X ∈ probeComm (liftAtoms L frt), ∀ Z ∈ probeComm (liftAtoms L frt),
        ∑ a, ∑ b, star (lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X a b) *
            lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ Z a b = ∑ a, ∑ b, star (X a b) * Z a b) ∧
      IsOfFinOrder (lineProbeCharge L hdiag scale frt hr₀ hrh₀ hW₀ ℓ) ∧
      lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ 1 = 1 ∧
      (∀ X ∈ probeComm (liftAtoms L frt), ∀ z a' b',
        passVec (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
            (lineLetterPass L hdiag scale frt hr₀ hrh₀ hW₀ ℓ).word)
            (lineLetterPass L hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state X (z, (a', b')) =
          (lineLetterPass L hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state z *
            lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X a' b')) ∧
    (∀ ℓ ℓ' : LineLetter N, lineProbeCharge L hdiag scale frt hr₀ hrh₀ hW₀ ℓ *
        lineProbeCharge L hdiag scale frt hr₀ hrh₀ hW₀ ℓ' =
      lineProbeCharge L hdiag scale frt hr₀ hrh₀ hW₀ ℓ' * lineProbeCharge L hdiag scale frt hr₀ hrh₀ hW₀ ℓ) ∧
    Finite (lineProbeGroup L hdiag scale frt (N := N) hr₀ hrh₀ hW₀) ∧
    (∀ ks : List WireKind,
      cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) *
          (pinchChannel (liftAtoms L frt) ⊗ₖ
            (groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ)) =
        ((groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ) ⊗ₖ
            pinchChannel (liftAtoms L frt)) *
          cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) ∧
      (∀ w, ((groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ) ⊗ₖ
            pinchChannel (liftAtoms L frt)) *ᵥ w = w →
        ∃ u, (pinchChannel (liftAtoms L frt) ⊗ₖ
            (groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ)) *ᵥ u = u ∧
          cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) *ᵥ u = w) ∧
      ∀ g ∈ lineProbeGroup L hdiag scale frt (N := N) hr₀ hrh₀ hW₀, ∀ k k₀ Z,
        g (chartPassBlockₗ L hdiag scale frt (groupChart L hdiag frt (r₀ := r₀) ks) k k₀ Z) =
          chartPassBlockₗ L hdiag scale frt (groupChart L hdiag frt (r₀ := r₀) ks) k k₀ (g Z)) := by
  refine ⟨fun ℓ => ⟨fun X => lineProbeCharge_apply L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X, ?_, ?_, ?_,
    lineProbeCharge_isOfFinOrder L hdiag scale frt hr₀ hrh₀ hW₀ ℓ, ?_, ?_⟩,
    lineProbeCharge_commute L hdiag scale frt hr₀ hrh₀ hW₀
      (oddProbeTransportsCommute_lift L hdiag scale frt hr₀ hrh₀ hW₀),
    lineProbeGroup_finite_lift L hdiag scale frt hr₀ hrh₀ hW₀,
    fun ks => groupPassage_maps_onto_and_commutes_translations L hdiag scale frt hr₀ hrh₀ hW₀ ks⟩
  · intro X _ Z hZ
    exact (probeTransport_mul (lineLetter_laws L hdiag scale frt hr₀ hrh₀ hW₀ ℓ).1
      (liftAtoms_transpose L frt) hZ).symm
  · exact fun X => lineTransport_conjTranspose L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X
  · intro X _ Z hZ
    exact probeTransport_inner (lineLetter_laws L hdiag scale frt hr₀ hrh₀ hW₀ ℓ).1
      (liftAtoms_transpose L frt) X hZ
  · exact probeTransport_one (lineLetter_laws L hdiag scale frt hr₀ hrh₀ hW₀ ℓ).1
  · intro X hX z a' b'
    exact probe_passage (wordCable_laws _ _ _) (lineLetter_laws L hdiag scale frt hr₀ hrh₀ hW₀ ℓ).2
      (lineLetter_laws L hdiag scale frt hr₀ hrh₀ hW₀ ℓ).1 (liftAtoms_transpose L frt) hX z a' b'

end SymPlGH.Paper.OddMoment
