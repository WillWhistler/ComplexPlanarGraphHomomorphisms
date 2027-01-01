module
public import SymPlGH.Paper.Section14PlusWrapCrossLetterMap
public import SymPlGH.Paper.Section14WrapCrossTableAppend

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.StepsDiscs.GateValue
open PlanarCounting.Statement (ExactFieldPresentation)

section Mapped

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S S' : CouponSignature n} (C : GateData T S')
  (f : Fin S.coupons → Fin S'.coupons) (hi : ∀ k, S'.input (f k) = S.input k)
  (ho : ∀ k, S'.output (f k) = S.output k) (v₀ : ∀ a, Fin (C.readers a))

theorem ew_readLetters_map : ∀ {u v : List (Fin n)} (e : Expr S u v),
    readLettersOf (Expr.mapSig f hi ho e) = readLettersOf e
  | _, _, .coupon k => by
      change readLettersOf (SymPlGH.Record.Direct.castTarget (ho k) (castSource (hi k) (Expr.coupon (f k)))) = []
      rw [readLettersOf_castTarget, readLettersOf_castSource]
      rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp a b => by simp only [Expr.mapSig, readLettersOf, ew_readLetters_map a, ew_readLetters_map b]
  | _, _, .tensor a b => by simp only [Expr.mapSig, readLettersOf, ew_readLetters_map a, ew_readLetters_map b]

theorem ew_readSlots_nil : ∀ {u v : List (Fin n)} (e : Expr S u v), readLettersOf e = [] → readSlots e = []
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .read _, h => absurd h (List.cons_ne_nil _ _)
  | _, _, .comp a b, h => by
      obtain ⟨ha,hb⟩ := List.append_eq_nil_iff.mp h
      simp only [readSlots, ew_readSlots_nil a ha, ew_readSlots_nil b hb, List.map_nil, List.append_nil]
  | _, _, .tensor a b, h => by
      obtain ⟨ha,hb⟩ := List.append_eq_nil_iff.mp h
      simp only [readSlots, ew_readSlots_nil a ha, ew_readSlots_nil b hb, List.map_nil, List.append_nil]

/-- Evaluation after embedding the signature, using the same reader assignment at every position. -/
def ewVal {u v : List (Fin n)} (e : Expr S u v) (p : wordPerm T.σ u = wordPerm T.σ v) : GateValue C :=
  eval C (Expr.mapSig f hi ho e) (labF C (fun _ => v₀) _) (labOne_labF C _ _) p

variable {u v w u' v' : List (Fin n)}

theorem ewVal_id (w : List (Fin n)) : ewVal C f hi ho v₀ (Expr.id w) rfl = ids C w := rfl

theorem ewVal_comp (a : Expr S u v) (b : Expr S v w)
    (pa : wordPerm T.σ u = wordPerm T.σ v) (pb : wordPerm T.σ v = wordPerm T.σ w) :
    ewVal C f hi ho v₀ (.comp a b) (pa.trans pb) =
      ewVal C f hi ho v₀ a pa ≫ₗ ewVal C f hi ho v₀ b pb :=
  eval_comp C (Expr.mapSig f hi ho a) (Expr.mapSig f hi ho b) (labF C (fun _ => v₀) _) (labOne_labF C _ _) pa pb

theorem ewVal_tensor (a : Expr S u v) (b : Expr S u' v')
    (pa : wordPerm T.σ u = wordPerm T.σ v) (pb : wordPerm T.σ u' = wordPerm T.σ v') :
    ewVal C f hi ho v₀ (.tensor a b) (by rw [wordPerm_append, wordPerm_append, pa, pb]) =
      ewVal C f hi ho v₀ a pa ⊠ₗ ewVal C f hi ho v₀ b pb :=
  eval_tensor C (Expr.mapSig f hi ho a) (Expr.mapSig f hi ho b) (labF C (fun _ => v₀) _) (labOne_labF C _ _) pa pb

theorem ewVal_castSource (hu : u = u') (e : Expr S u v) (p : wordPerm T.σ u' = wordPerm T.σ v) :
    ewVal C f hi ho v₀ (castSource hu e) p = ewVal C f hi ho v₀ e ((congrArg (wordPerm T.σ) hu).trans p) := by
  subst u'
  rfl

theorem ewVal_castTarget (hv : v = v') (e : Expr S u v) (p : wordPerm T.σ u = wordPerm T.σ v') :
    ewVal C f hi ho v₀ (SymPlGH.Record.Direct.castTarget hv e) p =
      ewVal C f hi ho v₀ e (p.trans (congrArg (wordPerm T.σ) hv).symm) := by
  subst v'
  rfl

theorem ewVal_crossStep {a : Fin n} {u₂ v₂ p₁ q₁ W U V : List (Fin n)} (e₂ : Expr S u₂ v₂) (e₁ : Expr S p₁ q₁)
    (h₃ : p₁ ++ W = [a] ++ v₂) (h₂ : q₁ ++ W = V) (h₁ : [a] ++ u₂ = U)
    (p : wordPerm T.σ U = wordPerm T.σ V)
    (p₁' : wordPerm T.σ p₁ = wordPerm T.σ q₁) (p₂' : wordPerm T.σ u₂ = wordPerm T.σ v₂) :
    ewVal C f hi ho v₀ (castSource h₁ (SymPlGH.Record.Direct.castTarget h₂ (Expr.comp
      (Expr.tensor (Expr.id [a]) e₂) (castSource h₃ (Expr.tensor e₁ (Expr.id W)))))) p =
      (ids C [a] ⊠ₗ ewVal C f hi ho v₀ e₂ p₂') ≫ₗ (ewVal C f hi ho v₀ e₁ p₁' ⊠ₗ ids C W) := by
  subst h₁ h₂
  have pa : wordPerm T.σ ([a] ++ u₂) = wordPerm T.σ ([a] ++ v₂) := by
    rw [wordPerm_append, wordPerm_append, p₂']
  have pt : wordPerm T.σ (p₁ ++ W) = wordPerm T.σ (q₁ ++ W) := by
    rw [wordPerm_append, wordPerm_append, p₁']
  have pb : wordPerm T.σ ([a] ++ v₂) = wordPerm T.σ (q₁ ++ W) := (congrArg (wordPerm T.σ) h₃).symm.trans pt
  rw [ewVal_castSource, ewVal_castTarget, ewVal_comp C _ _ _ _ _ _ pa pb, ewVal_castSource,
    ewVal_tensor C _ _ _ _ _ _ rfl p₂', ewVal_tensor C _ _ _ _ _ _ p₁' rfl, ewVal_id, ewVal_id]

end Mapped

end SymPlGH.Paper.Section14Record
