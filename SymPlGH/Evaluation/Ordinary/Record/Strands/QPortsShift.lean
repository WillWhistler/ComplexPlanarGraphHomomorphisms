module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitCutRoles

/-!
# The ports of the guarded roles from the steps of the labels

See Lemma 17.27.

The ports of a nonzero entry of a guarded role use of the coordinates of the tags only that a coordinate in the support
of the projector of a tag steps its labels by the transition of the tag (`hshift`). So they hold for any family of
projectors of the tags with that property (`ports_one_twoS`, `ports_two_zeroS`, `ports_exchS`; the ports of the roles
without a step, `ports_one_one`, `ports_line_one`, `ports_line_zero`, need nothing of the tags), in particular for
the projectors of the tags of type Q in the gauge.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Ports

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) {trXL : Bool → J₀ → J₀ → G}
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σ' : Fin T.letters → ι)
  {Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)}
  {tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n}
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)

/-- **The ports of a nonzero entry of a role from one letter to two**: the input at the first tag between the label and
the end of the input, the outputs at the second and third tags through the step of the second. -/
theorem ports_one_twoS (hshift : ∀ x v s, IsSortT ρ x → InSupp (Pt x v) s →
      (coordLabels Φ (someL σ') x s).2 = (tagSteps tagTr v : Equiv.Perm J₀) • (coordLabels Φ (someL σ') x s).1)
    (k : CompiledRole N W) (x x₁ x₂ : Fin T.letters)
    (hx₁ : IsSortT ρ x₁) (hw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) = [x])
    (hw' : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = [x₁, x₂]) (τ : Config d)
    (hP : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.1)
    (hQ₀ : ∀ y, outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.2.1)
    (hQ₁ : ∀ y, outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 1 y = Pt y τ.2.2) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l o i ≠ 0) :
    WordIn (PortSet ρ Φ σ' Pt 2 (fun m => if m = 0 then τ.2.1 else τ.2.2)
        (fun m => if m = 0 then (l, (tagSteps tagTr τ.2.1 : Equiv.Perm J₀) • l)
          else ((tagSteps tagTr τ.2.1 : Equiv.Perm J₀) • l, endOf ρ tagTr lineR k τ l))) _ o ∧
      WordIn (PortSet ρ Φ σ' Pt 1 (fun _ => τ.1) (fun _ => (l, endOf ρ tagTr lineR k τ l))) _ i := by
  obtain ⟨⟨q, hq0, hql, hqf⟩, ⟨p, hp0, hpl, hpf⟩, ho, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList τ)
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) l (endOf ρ tagTr lineR k τ l) o i hne
  refine ⟨wordIn_two hw' _ q o hqf ho _ fun t t' ht ht' hl hl' => ?_, wordIn_one hw _ p i hpf hi _ fun t ht hl => ?_⟩
  · rw [hQ₀] at ht
    rw [hQ₁] at ht'
    have st := hshift _ _ t hx₁ ht
    rw [hl, lab_zero, hq0] at st
    dsimp only at st
    refine ⟨⟨by norm_num, fun _ => ht, ?_⟩, ⟨by norm_num, fun _ => ht', ?_⟩⟩
    · rw [hl, lab_zero, hq0, st]
      simp only [↓reduceIte]
    · rw [hl', st, lab_eq_last q 2 (by rw [hw']; rfl), hql]
      simp only [one_ne_zero, ↓reduceIte]
  · rw [hP] at ht
    refine ⟨by norm_num, fun _ => ht, ?_⟩
    rw [hl, lab_zero, hp0, lab_eq_last p 1 (by rw [hw]; rfl), hpl]

/-- **The input ports of a nonzero entry of a role from two letters to none**: at the first and second tags through
the step of the first, from the label back to it. -/
theorem ports_two_zeroS (hshift : ∀ x v s, IsSortT ρ x → InSupp (Pt x v) s →
      (coordLabels Φ (someL σ') x s).2 = (tagSteps tagTr v : Equiv.Perm J₀) • (coordLabels Φ (someL σ') x s).1)
    (k : CompiledRole N W) (x₁ x₂ : Fin T.letters)
    (hx₁ : IsSortT ρ x₁) (hw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) = [x₁, x₂])
    (hw' : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = []) (τ : Config d)
    (hP₀ : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.1)
    (hP₁ : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 1 y = Pt y τ.2.1) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l o i ≠ 0) :
    WordIn (PortSet ρ Φ σ' Pt 2 (fun m => if m = 0 then τ.1 else τ.2.1)
      (fun m => if m = 0 then (l, (tagSteps tagTr τ.1 : Equiv.Perm J₀) • l)
        else ((tagSteps tagTr τ.1 : Equiv.Perm J₀) • l, l))) _ i := by
  obtain ⟨⟨q, hq0, hql, -⟩, ⟨p, hp0, hpl, hpf⟩, -, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList τ)
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) l (endOf ρ tagTr lineR k τ l) o i hne
  have hlen : ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))).length = 0 := by
    rw [hw']
    rfl
  have hc : endOf ρ tagTr lineR k τ l = l := by
    rw [← hql, ← hq0]
    exact congrArg q (Fin.ext (by rw [Fin.val_last, Fin.val_zero]; exact hlen))
  refine wordIn_two hw _ p i hpf hi _ fun t t' ht ht' hl hl' => ?_
  rw [hP₀] at ht
  rw [hP₁] at ht'
  have st := hshift _ _ t hx₁ ht
  rw [hl, lab_zero, hp0] at st
  dsimp only at st
  refine ⟨⟨by norm_num, fun _ => ht, ?_⟩, ⟨by norm_num, fun _ => ht', ?_⟩⟩
  · rw [hl, lab_zero, hp0, st]
    simp only [↓reduceIte]
  · rw [hl', st, lab_eq_last p 2 (by rw [hw]; rfl), hpl, hc]
    simp only [one_ne_zero, ↓reduceIte]

/-- **The ports of a nonzero entry of a line exchange**: the line from the label through its step and the input letter
from there to the end, at the first tag; the output letter from the label at the second tag and the line from its step
to the end. -/
theorem ports_exchS (hL : LineDims ρ lineR Φ (someL σ'))
    (hshift : ∀ x v s, IsSortT ρ x → InSupp (Pt x v) s →
      (coordLabels Φ (someL σ') x s).2 = (tagSteps tagTr v : Equiv.Perm J₀) • (coordLabels Φ (someL σ') x s).1)
    (k : CompiledRole N W)
    (ℓ : LineLetter N) (x : Fin T.letters) (hx : IsSortT ρ x)
    (hw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) =
      [ρ.letter (CompiledLetter.ofLine ℓ), x])
    (hw' : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) =
      [x, ρ.letter (CompiledLetter.ofLine ℓ)]) (τ : Config d)
    (hP : ∀ y, inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 1 y = Pt y τ.1)
    (hQ : ∀ y, outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) 0 y = Pt y τ.2.1) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hne : guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k τ l o i ≠ 0) :
    WordIn (PortSet ρ Φ σ' Pt 2 (fun _ => τ.2.1)
        (fun m => if m = 0 then (l, (tagSteps tagTr τ.2.1 : Equiv.Perm J₀) • l)
          else ((tagSteps tagTr τ.2.1 : Equiv.Perm J₀) • l, endOf ρ tagTr lineR k τ l))) _ o ∧
      WordIn (PortSet ρ Φ σ' Pt 2 (fun _ => τ.1)
        (fun m => if m = 0 then (l, lineR ℓ • l) else (lineR ℓ • l, endOf ρ tagTr lineR k τ l))) _ i := by
  obtain ⟨⟨q, hq0, hql, hqf⟩, ⟨p, hp0, hpl, hpf⟩, ho, hi⟩ :=
    cfgFamily_ports ρ roleOf Φ (someL σ') Pt Pg Fam (cfgList τ)
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) l (endOf ρ tagTr lineR k τ l) o i hne
  refine ⟨wordIn_two hw' _ q o hqf ho _ fun t t' ht _ hl hl' => ?_,
    wordIn_two hw _ p i hpf hi _ fun t t' _ ht' hl hl' => ?_⟩
  · rw [hQ] at ht
    have st := hshift _ _ t hx ht
    rw [hl, lab_zero, hq0] at st
    dsimp only at st
    refine ⟨⟨by norm_num, fun _ => ht, ?_⟩, ⟨by norm_num, fun hs => absurd rfl (hs ℓ), ?_⟩⟩
    · rw [hl, lab_zero, hq0, st]
      simp only [↓reduceIte]
    · rw [hl', st, lab_eq_last q 2 (by rw [hw']; rfl), hql]
      simp only [one_ne_zero, ↓reduceIte]
  · rw [hP] at ht'
    have st := line_step ρ lineR hL ℓ t
    rw [hl, lab_zero, hp0] at st
    dsimp only at st
    refine ⟨⟨by norm_num, fun hs => absurd rfl (hs ℓ), ?_⟩, ⟨by norm_num, fun _ => ht', ?_⟩⟩
    · rw [hl, lab_zero, hp0, st]
      simp only [↓reduceIte]
    · rw [hl', st, lab_eq_last p 2 (by rw [hw]; rfl), hpl]
      simp only [one_ne_zero, ↓reduceIte]

end Ports

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
