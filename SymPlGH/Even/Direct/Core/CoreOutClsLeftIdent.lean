module

public import SymPlGH.Even.Direct.Core.CoreWalkMapSigWithNative
public import SymPlGH.Evaluation.Odd.Record.Core.CoreOutputClassesRoute
public import SymPlGH.Even.Direct.RouteStrip.RouteStripChildLift
public import SymPlGH.Even.Direct.StripLeftWordPerm

/-!
# The output classes of the left outer identity of a word subdivision, from the walk with its coupons mapped

Lemma 14.36 (the output class of an outer identity is the table of the node read by its selected
word), read along a map of coupon signatures into the walk with its coupons mapped at given input and output
permutations.

The left outer identity of a word subdivision is an identity, not a leaf, so its output class is the class of the
left block of a column reached at its right lift under its selected output word (`coreOutCls`). Its selected output
word is the one of the left outer identity of the mapped subdivision in the walk with the coupons mapped
(`CoreVisit.outSel_mapSigWith`, `CoreVisit.mapSigWith_armCR`, `CoreVisit.mapSigWith_armTL`). So when that word, read
at the left lift of the identity, is a given selected word on the domain, the output class of the left outer identity
is the class of the column under that word (`coreOutCls_leftIdent_mapSigWith`). The port of the left outer identity
reads the far word of the subdivision, the letters of its node read forward (`portWord_left_of_ports`), so the left lift
of the identity is the lift of the typed copy of the node, which is also its class lookup
(`tabNodeLift_typedAddr_stripLift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

variable {n : ℕ} {S S' : CouponSignature n} {f : Fin S.coupons → Fin S'.coupons}
  {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} {H : Type} [Group H]
  {T : LiftedLetters R n H} {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {d N q : ℕ} {Wk : CoreWalk R S H d (T.moveSel readers hreaders) (Fin N → Fin q)}
  (hf : Function.Injective f) (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
  {i o : CExpr S' → H} (hi : ∀ c, i (CExpr.mapSig f c) = Wk.inProgram c) (ho : ∀ c, o (CExpr.mapSig f c) = Wk.outP c)

include hf hin hout hi ho in
/-- **The output classes of the left outer identity of a word subdivision are the classes of the columns under its
selected word** (Lemma 14.36): when the selected output word of the left outer identity of the mapped subdivision in the
walk with the coupons mapped, read at the left lift of the identity, is `g` on the domain, and the identity has the
same input and output permutation, the output class of the left outer identity of the subdivision at a column and a
class is the domain where the column is reached at the right lift of the identity and its image under `g` lies in the
class at the left lift of the identity. -/
theorem coreOutCls_leftIdent_mapSigWith (VC : WordClasses T M) (D : (Fin N → Fin q) → Prop)
    (localL stripL leafL : ℕ → Bool) (w : CoreVisit.Of Wk) {l : ℕ} {a b w₁ w₂ : ℕ × Bool} (Cc : CExpr S)
    (hio : Wk.outP (.identity w₁) = Wk.inProgram (.identity w₁))
    (g : (Fin N → Fin q) → SelWord R)
    (hsel : ∀ z, D z → T.selWord readers hreaders
      (RowVisit.outSel readers (Wk.mapSigWith f i o).code (Wk.mapSigWith f i o).act (Wk.mapSigWith f i o).inProgram
        (Wk.mapSigWith f i o).outP (Wk.mapSigWith f i o).ws (Wk.mapSigWith f i o).AL (Wk.mapSigWith f i o).HoutL
        (((CoreVisit.mapSigWith f Wk i o w).row.compR (Wk.mapSigWith f i o).code (Wk.mapSigWith f i o).act
          (Wk.mapSigWith f i o).inProgram (Wk.mapSigWith f i o).outP (Wk.mapSigWith f i o).ws (Wk.mapSigWith f i o).AL
          (Wk.mapSigWith f i o).HoutL (CExpr.mapSig f (.table l a b))
          (CExpr.mapSig f (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))).tensorL
          (Wk.mapSigWith f i o).code (Wk.mapSigWith f i o).act (Wk.mapSigWith f i o).inProgram
          (Wk.mapSigWith f i o).outP (Wk.mapSigWith f i o).ws (Wk.mapSigWith f i o).AL
          (CExpr.mapSig f (.identity w₁)) (CExpr.mapSig f (.tensor Cc (.identity w₂)))) z)
      (permLift (Wk.inProgram (.identity w₁)) (permLift (Wk.outP (.tensor Cc (.identity w₂))) w.row.ρ)) = g z)
    (col : Fin M.blocks) (K : Fin VC.classes) (z : Fin N → Fin q) :
    coreOutCls T readers hreaders VC Wk D localL stripL leafL
        (CoreVisit.armTL Wk (CoreVisit.armCR Wk w (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))
          (.identity w₁) (.tensor Cc (.identity w₂))) col K z ↔
      D z ∧ T.Reached M (permLift (Wk.outP (.tensor Cc (.identity w₂))) w.row.ρ) col ∧
        (M.leftOf (g z) col).bind
          (VC.classOf (permLift (Wk.inProgram (.identity w₁)) (permLift (Wk.outP (.tensor Cc (.identity w₂))) w.row.ρ)))
          = some K := by
  have hsel' : ∀ z, D z → T.selWord readers hreaders
      ((CoreVisit.armTL Wk (CoreVisit.armCR Wk w (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))
        (.identity w₁) (.tensor Cc (.identity w₂))).row.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL
          Wk.HoutL z)
      (permLift (Wk.inProgram (.identity w₁)) (permLift (Wk.outP (.tensor Cc (.identity w₂))) w.row.ρ)) = g z := by
    intro z hz
    rw [← hsel z hz, ← CoreVisit.outSel_mapSigWith hf hin hi ho, ← CoreVisit.mapSigWith_armTL Wk hin hout hi ho,
      ← CoreVisit.mapSigWith_armCR Wk hf hin hi ho]
    rfl
  unfold coreOutCls
  split_ifs with hk
  · exact absurd hk (by simp [coreKind, CoreVisit.armTL, RowVisit.tensorL])
  · show RowVisit.outCls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↔ _
    unfold RowVisit.outCls
    change D z ∧ T.Reached M (permLift (Wk.outP (.tensor Cc (.identity w₂))) w.row.ρ) col ∧
        (M.leftOf (T.selWord readers hreaders ((CoreVisit.armTL Wk (CoreVisit.armCR Wk w (.table l a b)
          (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) (.identity w₁) (.tensor Cc (.identity w₂))).row.outSel
            readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z)
          (permLift (Wk.outP (.identity w₁)) (permLift (Wk.outP (.tensor Cc (.identity w₂))) w.row.ρ))) col).bind
          (VC.classOf (permLift (Wk.outP (.identity w₁)) (permLift (Wk.outP (.tensor Cc (.identity w₂))) w.row.ρ)))
          = some K ↔ _
    rw [hio]
    constructor
    · rintro ⟨hd, hr, hc⟩
      exact ⟨hd, hr, by rwa [hsel' z hd] at hc⟩
    · rintro ⟨hd, hr, hc⟩
      exact ⟨hd, hr, by rwa [hsel' z hd]⟩

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

section Ports

variable {n : ℕ} {S : CouponSignature n}

/-- **The port of the left outer identity of a word subdivision reads the letters of its node**
(Lemmas 14.22 and 14.37): when the source of the strip coupon is the enlarged leg and its target the
far word `Y`, the leg and the
dual far word, and the node reads forward the letters of `Y`. -/
theorem portWord_left_of_ports {ws : WordProgram} {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {Cc : CExpr S}
    (hsw : StripWords ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))) {A₀ : ℕ}
    {Y : Word} (hsa : portWordAt ws a = enlargedLegWord A₀)
    (hsb : portWordAt ws b = Y ++ (enlargedLegWord A₀ ++ WordNode.dualWord Y)) (P : DecoProgram) {m : ℕ}
    (lo : Letter → Fin m) (j : ℕ) (hY : ((decoWordAt P j true).map Prod.fst).map lo = Y.map lo) :
    ((decoWordAt P j true).map Prod.fst).map lo = (portWordAt ws w₁).map lo := by
  obtain ⟨ht, hl⟩ := hsw
  have hlen : (portWordAt ws w₁).length = Y.length := by
    have h1 := congrArg List.length (ht.symm.trans hsb)
    simp only [List.length_append, hsa, WordNode.dualWord, List.length_map, List.length_reverse] at h1
    omega
  have hY' : portWordAt ws w₁ = Y := by
    have h2 := ht.symm.trans hsb
    exact (List.append_inj h2 hlen).1
  rw [hY', hY]

end Ports

section Lookup

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (P : DecoProgram)

/-- **The class lookup of the typed copy of a node at its lift in the orientation `true` is that lift.** -/
theorem tabNodeLift_typedAddr_stripLift (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {un : Letter → Fin R₀.letters}
    (hun : ∀ x l, un (tl x l) = lo x) (j : ℕ) (ρ : H) :
    tabNodeLift T.σ un (typedDecoProgram T lo tl P) (typedAddr j (stripLift T lo P j true ρ)) true ρ =
      stripLift T lo P j true ρ := by
  rw [tabNodeLift_typedAddr T lo tl P hmate hdual hun]
  simp [leftLift, stripLift, tabNodeLetters, decoWordAt]

end Lookup

end SymPlGH.Record.Direct
