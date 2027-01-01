module

public import SymPlGH.Paper.Section14RecordPlusBankBeta
public import SymPlGH.Paper.Section14CompositeValue

/-!
# The laws of the kit for the discs of the transports (Section 14.10, Lemma 14.43)

The discs of the family write the inverse map `β` of a string past a bank wire through the inclusions of the bank
wires into the matrices of the colour wire of their side and the crossings of the colour (`PlusCatalogue.betaInvRV`).
`KitBetaLaw` says that, at every bank wire spelled as a dual current, this composite is the transport of the table
with its two current legs bent, the value of the inverse transport of the kit (`KitAtBent`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (dimE : ℕ → ℕ) (K : RecordKit)

/-- **The law of `β` through the crossings of the colour**: at a wire `w` with an inclusion in the catalogue (a bank
wire), spelled as the dual current `(N, true)`, with `M` the current carried back across the dual of the expansion
`Y` of `W` a bank current whose transport past `Y` is `N`, and `nn` the last letter of the target of the inverse
transport of the kit, the composite of the inclusion of `K.wire w`, the colour passing `Y` from its left, the dual
colour passing `Y` from its left and the adjoint of the inclusion of `nn` is the transport `transV Y M` with its two
current legs bent. -/
def KitBetaLaw : Prop :=
  ∀ (W : Word) (w : ℕ) (N : ℕ), (Cat.inclusion (Cat.side (K.wire w)) (K.wire w)).isSome →
    Cat.wl (K.wire w) = [(N, true)] →
    Cat.bank (Cat.trW (WordNode.dualWord (Cat.flatW W)) N) →
    Cat.trW (Cat.flatW W) (Cat.trW (WordNode.dualWord (Cat.flatW W)) N) = N →
    ∀ nn : Letter, (K.transport W w true).tgt = W ++ [nn] →
      NVal.EqOn dimE (Cat.betaInvRV dimE (Cat.flatW W) (K.wire w) nn)
        (currentBendV dimE (Cat.transV (Cat.flatW W) (Cat.trW (WordNode.dualWord (Cat.flatW W)) N)) (Cat.flatW W) N
          (Cat.trW (WordNode.dualWord (Cat.flatW W)) N))

/-- **The crossings of the colour with a concatenation are the crossings with its parts**, one after the other: the
colour passing `Y₁ Y₂` from its left is the colour passing `Y₁`, then `Y₂`, and so for the dual colour; for strings
with the property `old`. -/
def CrossAppendLaw (old : Word → Prop) : Prop :=
  ∀ (s : Bool) (Y₁ Y₂ : Word), old Y₁ → old Y₂ →
    NVal.EqOn dimE (Cat.crossRight1V dimE s false (Y₁ ++ Y₂))
        (NVal.comp dimE (NVal.tensor (Cat.crossRight1V dimE s false Y₁) (NVal.idOn Y₂))
          (NVal.tensor (NVal.idOn Y₁) (Cat.crossRight1V dimE s false Y₂))) ∧
      NVal.EqOn dimE (Cat.crossDualV dimE s (Y₁ ++ Y₂))
        (NVal.comp dimE (NVal.tensor (Cat.crossDualV dimE s Y₁) (NVal.idOn Y₂))
          (NVal.tensor (NVal.idOn Y₁) (Cat.crossDualV dimE s Y₂)))

/-- **Two crossings of one letter in sequence**, the first with `Y₁`, then with `Y₂`. -/
theorem seqCross_f {d : ℕ → ℕ} (R1 R2 : NVal) (A : Letter) (Y1 Y2 : Word) (hs1 : R1.src = A :: Y1)
    (ht1 : R1.tgt = Y1 ++ [A]) (hs2 : R2.src = A :: Y2) (ht2 : R2.tgt = Y2 ++ [A]) {y1 y2 z1 z2 : List ℕ} {v x : ℕ}
    (vy1 : Valid d Y1 y1) (vz1 : Valid d Y1 z1) (vz2 : Valid d Y2 z2) :
    (NVal.comp d (NVal.tensor R1 (NVal.idOn Y2)) (NVal.tensor (NVal.idOn Y1) R2)).f (y1 ++ (y2 ++ [v]))
        (x :: (z1 ++ z2)) =
      ∑ k : Fin (d A.1), R1.f (y1 ++ [k.val]) (x :: z1) * R2.f (y2 ++ [v]) (k.val :: z2) := by
  obtain ⟨s1, t1, f1⟩ := R1
  obtain ⟨s2, t2, f2⟩ := R2
  dsimp only at hs1 ht1 hs2 ht2
  subst hs1 ht1 hs2 ht2
  have ly1 := valid_length vy1
  have lz1 := valid_length vz1
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn])]
  show sumOver d ((Y1 ++ [A]) ++ Y2) _ = _
  rw [sumOver_app, sumOver_app]
  have step : ∀ a, Valid d Y1 a → ∀ b, Valid d [A] b → ∀ c, Valid d Y2 c →
      (NVal.tensor (NVal.idOn Y1) ⟨A :: Y2, Y2 ++ [A], f2⟩).f (y1 ++ (y2 ++ [v])) (a ++ b ++ c) *
        (NVal.tensor ⟨A :: Y1, Y1 ++ [A], f1⟩ (NVal.idOn Y2)).f (a ++ b ++ c) (x :: (z1 ++ z2)) =
      (if y1 = a then 1 else 0) * (f1 (a ++ b) (x :: z1) * f2 (y2 ++ [v]) (b ++ c) * (if c = z2 then 1 else 0)) := by
    intro a ha b hb c hc
    have la := valid_length ha
    have lb : b.length = 1 := valid_length hb
    simp only [NVal.tensor_f, NVal.idOn, List.length_append, List.length_cons, List.length_singleton]
    rw [List.append_assoc, List.take_left' (l₁ := a) la, List.drop_left' (l₁ := a) la,
      List.take_left' (l₁ := y1) ly1, List.drop_left' (l₁ := y1) ly1]
    have e1 : List.take (List.length Y1 + (([] : Word).length + 1)) (a ++ (b ++ c)) = a ++ b := by
      rw [← List.append_assoc]; exact List.take_left' (by simp [la, lb])
    have e2 : List.drop (List.length Y1 + (([] : Word).length + 1)) (a ++ (b ++ c)) = c := by
      rw [← List.append_assoc]; exact List.drop_left' (by simp [la, lb])
    have e3 : List.take (List.length Y1 + 1) (x :: (z1 ++ z2)) = x :: z1 := by
      rw [show x :: (z1 ++ z2) = (x :: z1) ++ z2 from rfl]; exact List.take_left' (by simp [lz1])
    have e4 : List.drop (List.length Y1 + 1) (x :: (z1 ++ z2)) = z2 := by
      rw [show x :: (z1 ++ z2) = (x :: z1) ++ z2 from rfl]; exact List.drop_left' (by simp [lz1])
    rw [e1, e2, e3, e4]
    by_cases hc' : c = z2 <;> simp [hc']; ring
  refine (sumOver_congr d Y1 fun a ha => sumOver_congr d [A] fun b hb => sumOver_congr d Y2 fun c hc =>
    step a ha b hb c hc).trans ?_
  simp only [sumOver_mul_left]
  rw [sumOver_delta_l d Y1 y1 vy1]
  simp only [sumOver_delta_r d Y2 z2 vz2]
  rfl

end SymPlGH.Paper.Section14Composite
