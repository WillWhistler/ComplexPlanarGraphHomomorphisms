module

public import SymPlGH.Paper.Section14PlusDiscLabK
public import SymPlGH.Paper.Section14PlusColourDropUnique

/-!
# The completion with the colour readers replaced reads no slot of a replaced reader (proof of Lemma 14.36)

The labels of an expression with the readers at the coordinates `P` replaced by identities (`dropLab`) at the
completion of a prescription (`fillL`) do not read the prescription at the slots of the replaced readers
(`DropSlot`): a replaced reader keeps only its list, which is `1`, and the lists at the composites and tensor products
are forced by the top labels of their arms, which the replacement keeps (`top_dropLab`).

* `dropLab_fillL_congr`: **two prescriptions that agree off the slots of the replaced readers give the same labels
  with the readers replaced**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record

section DropFill

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (σ : Fin n → H) {G : Type} [Group G] {d : ℕ}
  (code : G ↪ Fin d) {readers : Fin n → ℕ} (hpos : ∀ a, 0 < readers a) (act : H → G → G)

/-- **Two prescriptions that agree off the slots of the replaced readers give the same labels with the readers
replaced.** -/
theorem dropLab_fillL_congr : ∀ (P : ℕ → Bool) (pres pres' : ℕ → Option (Fin d)) (ρ : H) {u v : List (Fin n)}
    (e : Expr S u v), (∀ i < Expr.arity e, ¬ DropSlot P e i → pres i = pres' i) →
      dropLab P e (fillL σ code hpos act pres ρ e : Expr.Labels G readers e) =
        dropLab P e (fillL σ code hpos act pres' ρ e)
  | _, pres, pres', _, _, _, .coupon _, h => by
      simp only [dropLab, fillL, h 0 (by simp [Expr.arity]) (fun h => h.elim)]
      rfl
  | _, _, _, _, _, _, .id _, _ => rfl
  | P, pres, pres', ρ, _, _, .read a, h => by
      change readOrIdLab (P 1) a (fillL σ code hpos act pres ρ (Expr.read (S := S) a) : Expr.Labels G readers _) =
        readOrIdLab (P 1) a (fillL σ code hpos act pres' ρ (Expr.read (S := S) a))
      cases hP : P 1 with
      | true => rfl
      | false =>
          have h1 := h 1 (by simp [Expr.arity]) (fun h' => by rw [h'.2] at hP; cases hP)
          simp only [readOrIdLab, fillL, h1]
          rfl
  | P, pres, pres', ρ, _, _, .comp f g, h => by
      have hf := dropLab_fillL_congr (fun i => P (i + 1)) (fun i => pres (i + 1)) (fun i => pres' (i + 1)) ρ f
        (fun i hi hd => h _ (by simp only [Expr.arity]; omega) (fun hd' => by
          rcases hd' with ⟨-, -, hd'⟩ | ⟨h1, -⟩
          · exact hd (by simpa using hd')
          · omega))
      have hg := dropLab_fillL_congr (fun i => P (i + (1 + Expr.arity f))) (fun i => pres (i + (1 + Expr.arity f)))
        (fun i => pres' (i + (1 + Expr.arity f))) ρ g
        (fun i hi hd => h _ (by simp only [Expr.arity]; omega) (fun hd' => by
          rcases hd' with ⟨-, h2, -⟩ | ⟨-, hd'⟩
          · omega
          · exact hd (by rwa [show i + (1 + Expr.arity f) - 1 - Expr.arity f = i by omega] at hd')))
      have tf := (top_dropLab _ f _).symm.trans ((congrArg (Expr.top _) hf).trans (top_dropLab _ f _))
      have tg := (top_dropLab _ g _).symm.trans ((congrArg (Expr.top _) hg).trans (top_dropLab _ g _))
      simp only [dropLab, fillL, hf, hg, tf, tg]
      rfl
  | P, pres, pres', ρ, _, _, .tensor (v' := v') f g, h => by
      have hf := dropLab_fillL_congr (fun i => P (i + 1)) (fun i => pres (i + 1)) (fun i => pres' (i + 1))
        (leftLift σ v' ρ) f
        (fun i hi hd => h _ (by simp only [Expr.arity]; omega) (fun hd' => by
          rcases hd' with ⟨-, -, hd'⟩ | ⟨h1, -⟩
          · exact hd (by simpa using hd')
          · omega))
      have hg := dropLab_fillL_congr (fun i => P (i + (1 + Expr.arity f))) (fun i => pres (i + (1 + Expr.arity f)))
        (fun i => pres' (i + (1 + Expr.arity f))) ρ g
        (fun i hi hd => h _ (by simp only [Expr.arity]; omega) (fun hd' => by
          rcases hd' with ⟨-, h2, -⟩ | ⟨-, hd'⟩
          · omega
          · exact hd (by rwa [show i + (1 + Expr.arity f) - 1 - Expr.arity f = i by omega] at hd')))
      have tf := (top_dropLab _ f _).symm.trans ((congrArg (Expr.top _) hf).trans (top_dropLab _ f _))
      have tg := (top_dropLab _ g _).symm.trans ((congrArg (Expr.top _) hg).trans (top_dropLab _ g _))
      simp only [dropLab, fillL, hf, hg, tf, tg]
      rfl

end DropFill

end SymPlGH.Paper.Section14Record
