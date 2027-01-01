module

public import SymPlGH.Evaluation.Ordinary.Record.PinchSingle
public import SymPlGH.Evaluation.Ordinary.ClassExtraCodePass

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code-natural presentation of every value and the zero case

See Lemma 17.9. Every nonempty connected input has its
value presented as a core passed by a projection `E` applied to the field states of its consumed
lines (`pinchPresentation`), given the passing of the physical role coupons (`RolesPass`). For the
code projection the generated maps, idempotence and the naturality of the passage are proved
(`codePK_hgen`, `codePK_natE`), which gives the code-natural presentation (`codePresentation_phys`)
and, with the code charges of the line states, the zero case of the value identity for the code
charge of the lines (`hzero_codeLineCharge_phys`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix

variable {q : ℕ} (P : Presentation q)
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {N r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- The lines consumed by the single vertex: the even line of degree zero. -/
theorem consumedLines_nil (hN : 0 < N) : consumedLines hN [] = [(residue hN 0, false)] := by
  simp [consumedLines, consumptionOrder, vertexCountN, vertexLine, degreeAt]

/-- **The code-natural presentation of the value of the single vertex.** -/
theorem pinchPresentation_single (hN : 0 < N) (hNe : Even N) (hper : ∀ x, Lf.rowPhase x ^ N = 1)
    (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
    (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
      PlaneTreeCorrectOn (farOne G.val.val.val.edges)
        ((List.range G.val.val.val.vertices).map fun i => (false, i))
        G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
    {E : Matrix (Fin Lf.order × Fin Lf.order) (Fin Lf.order × Fin Lf.order) ℂ}
    (hgen : ∀ {X Y : Word Unit} {g : Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) Y)
        (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) X) ℂ},
      g ∈ (codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).homSpan X Y →
        ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E g)
    (G : NonemptyConnectedPublicGraphInput) (hemp : (code G).2.1 = []) :
    ∃ (Dc : Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) .empty)
        (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
          (lineWord (physLineWord P Lf hdiag scale frt hr₀ hrh₀ hW₀) (consumedLines hN (code G).2.1))) ℂ)
      (c : ℂ), c ≠ 0 ∧ ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E Dc ∧
      P.field.complexEmbedding (value P G.val.val) =
        c * (Dc *ᵥ lineState (triangleDataOfLift Lf hdiag) (codeAtomsOf (liftCodeModel Lf frt))
          (physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀) (consumedLines hN (code G).2.1)) () := by
  -- the value of the single vertex is `q`
  have hid := physValueIdentity P Lf hdiag scale frt hr₀ hrh₀ hW₀ hN hper code hcode G
  have hval := value_compiledExprOf_counit (physCoordsP Lf hdiag scale frt hr₀ hrh₀ hW₀ P.field)
    (roleMatP P Lf hdiag scale frt hr₀ hrh₀ hW₀) (phys_role_laws P Lf hdiag scale frt hr₀ hrh₀ hW₀) hN
    (fun l => some l) (code G) (Or.inl hemp)
  have hsc : compiledScalar hN (fun l => some l) (1 : P.field.K) (physSingle P Lf) (fun _ => 1) (code G) =
      physSingle P Lf := by
    unfold compiledScalar; dsimp only; simp [hemp]
  have hn : (Lf.order : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Lf.order_pos.ne'
  have hq : P.field.complexEmbedding (value P G.val.val) = (q : ℂ) := by
    refine hid.trans ((congrArg₂ (fun a b => a * b) (congrArg _ hsc) hval).trans ?_)
    simp only [physSingle, map_div₀, map_natCast]
    field_simp
  obtain ⟨x0, -⟩ : ∃ x : Fin q, Lf.rowClass x = ⟨0, Lf.order_pos⟩ := by
    have h := Lf.row_card ⟨0, Lf.order_pos⟩
    have hpos := Lf.rowSize_pos
    rw [← h] at hpos
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨x, hx⟩
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos x0).ne'
  -- the costate of the single line
  have key : ∀ l : List (LineLetter N), l = [(residue hN 0, false)] →
      ∃ (Dc : Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) .empty)
          (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
            (lineWord (physLineWord P Lf hdiag scale frt hr₀ hrh₀ hW₀) l)) ℂ)
        (c : ℂ), c ≠ 0 ∧ ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E Dc ∧
        P.field.complexEmbedding (value P G.val.val) =
          c * (Dc *ᵥ lineState (triangleDataOfLift Lf hdiag) (codeAtomsOf (liftCodeModel Lf frt))
            (physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀) l) () := by
    rintro l rfl
    obtain ⟨Dc, hD, hne⟩ := single_costate Lf hdiag scale frt hr₀ hrh₀ hW₀ hN hNe hper hgen
      ((compiledLetterIdx N).symm (compiledLetterIdx N (CompiledLetter.ofLine (residue hN 0, false))))
      ((compiledLetterIdx N).symm_apply_apply _)
    refine ⟨Dc, (q : ℂ) / (Dc *ᵥ fun z => physVec Lf hdiag scale frt hr₀ hrh₀ hW₀
        ((compiledLetterIdx N).symm (compiledLetterIdx N (CompiledLetter.ofLine (residue hN 0, false))))
        ⟨0, Lf.order_pos⟩ z.1 * 1) (), div_ne_zero hq0 hne, hD, ?_⟩
    rw [hq]
    exact (div_mul_cancel₀ _ hne).symm
  exact key _ (by rw [hemp]; exact consumedLines_nil hN)


/-- **The code-natural presentation of every value** (Lemma 17.9): for a projection `E`
passing the generated maps, idempotent, natural for the passage past every word, and passing the
physical role coupons. -/
theorem pinchPresentation (hN : 0 < N) (hNe : Even N) (hper : ∀ x, Lf.rowPhase x ^ N = 1)
    (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
    (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
      PlaneTreeCorrectOn (farOne G.val.val.val.edges)
        ((List.range G.val.val.val.vertices).map fun i => (false, i))
        G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
    {E : Matrix (Fin Lf.order × Fin Lf.order) (Fin Lf.order × Fin Lf.order) ℂ}
    (hgen : ∀ {X Y : Word Unit} {g : Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) Y) (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) X) ℂ},
      g ∈ (codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).homSpan X Y → ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E g)
    (idem : E * E = E)
    (natE : ∀ W : Word Unit, NaturalLeft (codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))) (codeCross (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))))
      (X := pair) (X' := pair) E W)
    (hroles : RolesPass P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) E) (G : NonemptyConnectedPublicGraphInput) :
    ∃ (Dc : Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) .empty)
        (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) (lineWord (physLineWord P Lf hdiag scale frt hr₀ hrh₀ hW₀) (consumedLines hN (code G).2.1))) ℂ)
      (c : ℂ), c ≠ 0 ∧ ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E Dc ∧
      P.field.complexEmbedding (value P G.val.val) =
        c * (Dc *ᵥ lineState (triangleDataOfLift Lf hdiag) (codeAtomsOf (liftCodeModel Lf frt)) (physLineState P Lf hdiag scale frt hr₀ hrh₀ hW₀) (consumedLines hN (code G).2.1)) () := by
  by_cases hemp : (code G).2.1 = []
  · exact pinchPresentation_single P Lf hdiag scale frt hr₀ hrh₀ hW₀ hN hNe hper code hcode hgen G hemp
  · exact pinchPresentation_nonempty P Lf hdiag scale frt hr₀ hrh₀ hW₀ hN hNe hper code hcode hgen idem natE hroles G hemp

end SymPlGH.Evaluation.Ordinary.TypedRecord
