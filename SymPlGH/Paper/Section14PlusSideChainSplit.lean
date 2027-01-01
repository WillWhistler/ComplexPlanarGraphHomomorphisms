module

public import SymPlGH.Paper.Section14PlusSideChainBend

/-!
# A bent composite splits along the current between its parts (proof of Lemma 14.36, with Lemma 14.43)

For `z = (Y₁ ⊗ x₂) ; (t ⊗ Y₂) : Y₁ Y₂ b → a Y₁ Y₂`, with `t : Y₁ k → a Y₁` a part with no prescribed code and
`x₂ : Y₂ b → k Y₂` any part, the bent map `z` (`CodedE.bendC`) is the bent `t` beside `Y₂`, then `Y₁` beside the bent
`x₂` (`alike_bendC_split`), when the cup of `k` beside `k`, then `k` beside the cap of `k`, is the identity of `k`
(the snake). The parts of the two sides with no prescribed code after `x₂` agree by the snake
(`alike_tail_snake`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators Kronecker

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {Dt : PTData S d}

namespace CodedE

variable (q r : List (Fin n)) (a a' k k' b b' : Fin n)

theorem tail_hX : q ++ ([k'] ++ (([k] ++ r) ++ [b'])) = ([] ++ (q ++ [k'])) ++ (([k] ++ r) ++ [b']) := by simp

theorem tail_hT : ((q ++ [k]) ++ r) ++ [b'] = q ++ (([k] ++ r) ++ [b']) := by simp

theorem cast_comp_src {u u' v w : List (Fin n)} (y : CodedE Dt u v) (c : CodedE Dt v w) (h : u = u') :
    (y.comp c).cast h rfl = (y.cast h rfl).comp c := by
  subst h
  rfl

/-- **The parts after the map on the right agree by the snake.** -/
theorem alike_tail_snake (tb : CodedE Dt (q ++ [k]) ([a] ++ q)) (htb : tb.IsFree) (cupk : CodedE Dt [] [k, k'])
    (capa : CodedE Dt [a', a] []) (hcapa : capa.IsFree) (capk : CodedE Dt [k', k] [])
    (hcapk : capk.IsFree)
    (hsnake : ((cupk.tensor (idW [k])).comp ((idW [k]).tensor capk)).Alike (idW (Dt := Dt) [k])) :
    (((bendC a a' k k' q tb cupk capa).tensor (idW (([k] ++ r) ++ [b']))).comp
        (((idW q).tensor ((capk.tensor (idW (r ++ [b']))).cast (bend_h3 k k' b' r) rfl)).cast
          (tail_hX q r k k' b') rfl)).Alike
      (((idW [a']).tensor (((tb.tensor (idW r)).tensor (idW [b'])).cast (tail_hT q r k b') rfl)).comp
        ((capa.tensor (idW ((q ++ r) ++ [b']))).cast (bend_h3 a a' b' (q ++ r)) rfl)) := by
  set Wr := r ++ [b'] with hWr
  set V := ([k] ++ r) ++ [b'] with hV
  set capkW : CodedE Dt ([k'] ++ V) ([] ++ Wr) := (capk.tensor (idW Wr)).cast (bend_h3 k k' b' r) rfl with hcapkW
  set Yk : CodedE Dt (q ++ ([k'] ++ V)) (q ++ ([] ++ Wr)) := (idW q).tensor capkW with hYk
  set Tq := bendTop a k k' q tb cupk with hTq
  have fcapkW : capkW.IsFree := (hcapk.tensor (IsFree.idW _)).cast _ _
  -- the bent part beside the rest
  have s0 : ((bendC a a' k k' q tb cupk capa).tensor (idW V)).Alike
      ((((idW [a']).tensor Tq).tensor (idW V)).comp
        (((capa.tensor (idW (q ++ [k']))).cast (bend_h3 a a' k' q) rfl).tensor (idW V))) :=
    (Alike.tensor (alike_bendC a a' k k' q tb cupk capa) (Alike.refl _)).trans (alike_tensor_comp_id _ _)
  -- the cap of `a` passes the cap of `k`
  have sa : ((((capa.tensor (idW (q ++ [k']))).cast (bend_h3 a a' k' q) rfl).tensor (idW V)).comp
        (((idW q).tensor capkW).cast (tail_hX q r k k' b') rfl)).Alike
      (((idW [a', a]).tensor Yk).comp (capa.tensor (idW (q ++ ([] ++ Wr))))) := by
    have h1 : (((capa.tensor (idW (q ++ [k']))).cast (bend_h3 a a' k' q) rfl).tensor (idW V)).Alike
        (capa.tensor (idW (q ++ ([k'] ++ V)))) :=
      (Alike.tensor (alike_cast _ _ _) (Alike.refl _)).trans ((alike_tensor_assoc _ _ _).trans
        (Alike.tensor (Alike.refl _) ((alike_idW_tensor_idW _ _).trans (alike_idW_of_eq (by simp [hV, hWr])))))
    have h2 : (((idW q).tensor capkW).cast (tail_hX q r k k' b') rfl).Alike ((idW (Dt := Dt) []).tensor Yk) :=
      (alike_cast _ _ _).trans (alike_idW_nil_tensor _).symm
    exact (Alike.comp h1 h2).trans (alike_swap_free hcapa Yk)
  -- the rest of the right side: the bent part beside the rest, then the caps
  have hb : [a] ++ (q ++ ([k'] ++ V)) = (([a] ++ q) ++ [k']) ++ V := by simp [hV, hWr]
  have h2 : [a', a] ++ (q ++ ([k'] ++ V)) = ([a'] ++ (([a] ++ q) ++ [k'])) ++ V := by simp [hV, hWr]
  have sb : ((((idW [a']).tensor Tq).tensor (idW V)).compC
        (((idW [a', a]).tensor Yk).comp (capa.tensor (idW (q ++ ([] ++ Wr))))) h2).Alike
      (((idW [a']).tensor ((Tq.tensor (idW V)).comp (((idW [a]).tensor Yk).cast hb rfl))).comp
        (capa.tensor (idW (q ++ ([] ++ Wr))))) := by
    unfold compC
    rw [cast_comp_src]
    refine (alike_comp_assoc _ _ _).symm.trans (Alike.comp ?_ (Alike.refl _))
    refine Alike.trans ?_ (alike_tensor_id_comp _ _).symm
    refine Alike.comp (alike_tensor_assoc _ _ _) ?_
    refine (alike_cast _ _ _).trans (Alike.trans ?_ (Alike.tensor (Alike.refl _) (alike_cast hb rfl _)).symm)
    exact (Alike.tensor (alike_idW_append [a'] [a]) (Alike.refl _)).trans (alike_tensor_assoc _ _ _)
  -- inside: the map `t` passes the cap of `k`
  have hc : (q ++ [k]) ++ ([k'] ++ V) = (q ++ [k, k']) ++ V := by simp [hV, hWr]
  have sd : ((Tq.tensor (idW V)).comp (((idW [a]).tensor Yk).cast hb rfl)).Alike
      ((((idW q).tensor cupk).tensor (idW V)).comp
        ((((idW (q ++ [k])).tensor capkW).cast hc rfl).comp (tb.tensor (idW ([] ++ Wr))))) := by
    have e1 : (Tq.tensor (idW V)).Alike ((((idW q).tensor cupk).tensor (idW V)).comp
        ((tb.tensor (idW ([k'] ++ V))).cast hc rfl)) := by
      refine (alike_tensor_comp_id _ _).trans (Alike.comp (Alike.refl _) ?_)
      refine Alike.trans ?_ (alike_cast _ _ _).symm
      exact (Alike.tensor (alike_cast _ _ _) (Alike.refl _)).trans ((alike_tensor_assoc _ _ _).trans
        (Alike.tensor (Alike.refl _) (alike_idW_tensor_idW _ _)))
    have e2 : ((idW [a]).tensor Yk).Alike ((idW ([a] ++ q)).tensor capkW) :=
      (alike_tensor_assoc _ _ _).symm.trans (Alike.tensor (alike_idW_tensor_idW _ _) (Alike.refl _))
    have e3 : ((tb.tensor (idW ([k'] ++ V))).comp ((idW ([a] ++ q)).tensor capkW)).Alike
        (((idW (q ++ [k])).tensor capkW).comp (tb.tensor (idW ([] ++ Wr)))) := alike_swap_free htb capkW
    refine (Alike.comp e1 ((alike_cast _ _ _).trans e2)).trans ?_
    refine (alike_comp_assoc _ _ _).trans (Alike.comp (Alike.refl _) ?_)
    rw [← cast_comp_src]
    refine (alike_cast _ _ _).trans (e3.trans ?_)
    rw [← cast_comp_src]
    exact (alike_cast _ _ _).symm
  -- the snake
  have se : ((((idW q).tensor cupk).tensor (idW V)).comp (((idW (q ++ [k])).tensor capkW).cast hc rfl)).Alike
      (idW (Dt := Dt) ((q ++ [k]) ++ ([] ++ Wr))) := by
    have f1 : (((idW q).tensor cupk).tensor (idW V)).Alike
        ((idW q).tensor (((cupk.tensor (idW [k])).tensor (idW Wr)))) :=
      (alike_tensor_assoc _ _ _).trans (Alike.tensor (Alike.refl _) ((Alike.tensor (Alike.refl _)
        ((alike_idW_of_eq (by simp [hV, hWr])).trans (alike_idW_append [k] Wr))).trans (alike_tensor_assoc _ _ _).symm))
    have f2 : (((idW (q ++ [k])).tensor capkW).cast hc rfl).Alike
        ((idW q).tensor ((((idW [k]).tensor capk).tensor (idW Wr)))) :=
      (alike_cast _ _ _).trans ((Alike.tensor (alike_idW_append q [k]) (Alike.refl _)).trans
        ((alike_tensor_assoc _ _ _).trans (Alike.tensor (Alike.refl _) ((Alike.tensor (Alike.refl _)
          (alike_cast _ _ _)).trans (alike_tensor_assoc _ _ _).symm))))
    refine (Alike.comp f1 f2).trans ((alike_tensor_id_comp _ _).symm.trans ?_)
    refine (Alike.tensor (Alike.refl _) ((alike_tensor_comp_id _ _).symm.trans
      ((Alike.tensor hsnake (Alike.refl _)).trans (alike_idW_tensor_idW _ _)))).trans ?_
    exact (alike_idW_tensor_idW _ _).trans (alike_idW_of_eq (by simp [hV, hWr]))
  -- assembly
  have sR : ((((idW [a']).tensor Tq).tensor (idW V)).comp
        ((((capa.tensor (idW (q ++ [k']))).cast (bend_h3 a a' k' q) rfl).tensor (idW V)).comp
          (((idW q).tensor capkW).cast (tail_hX q r k k' b') rfl))).Alike
      (((idW [a']).tensor (tb.tensor (idW ([] ++ Wr)))).comp (capa.tensor (idW (q ++ ([] ++ Wr))))) := by
    refine (alike_compC h2 (Alike.refl _) sa.symm).symm.trans (sb.trans (Alike.comp ?_ (Alike.refl _)))
    refine Alike.tensor (Alike.refl _) (sd.trans ?_)
    refine (alike_comp_assoc _ _ _).symm.trans ((Alike.comp se (Alike.refl _)).trans ?_)
    exact alike_comp_idW_left _
  refine (Alike.comp s0 (Alike.refl _)).trans ((alike_comp_assoc _ _ _).trans (sR.trans ?_))
  refine Alike.comp (Alike.tensor (Alike.refl _) ?_) ((alike_cast _ _ _).trans
    (Alike.tensor (Alike.refl _) (alike_idW_of_eq (by simp [hV, hWr]))).symm |>.symm)
  refine Alike.trans ?_ (alike_cast _ _ _).symm
  refine Alike.trans ?_ (alike_tensor_assoc _ _ _).symm
  exact Alike.tensor (Alike.refl _) ((alike_idW_of_eq (by simp [hV, hWr])).trans (alike_idW_append r [b']))

theorem split_h1 : (q ++ [k]) ++ r = q ++ ([k] ++ r) := by simp
theorem split_h2 : q ++ (r ++ [b]) = (q ++ r) ++ [b] := by simp
theorem split_h3 : ([a] ++ q) ++ r = [a] ++ (q ++ r) := by simp
theorem split_hR : q ++ ([k'] ++ (r ++ [])) = ([] ++ (q ++ [k'])) ++ r := by simp

/-- **A bent composite splits along the current between its parts**: for `t : Y₁ k → a Y₁` with no prescribed code
and `x₂ : Y₂ b → k Y₂`, the bent `(Y₁ ⊗ x₂) ; (t ⊗ Y₂)` is the bent `t` beside `Y₂`, then `Y₁` beside the bent `x₂`,
when the snake of `k` is the identity. -/
theorem alike_bendC_split (tb : CodedE Dt (q ++ [k]) ([a] ++ q)) (htb : tb.IsFree) (X2 : CodedE Dt (r ++ [b]) ([k] ++ r))
    (cupb : CodedE Dt [] [b, b']) (cupk : CodedE Dt [] [k, k']) (hcupk : cupk.IsFree) (capa : CodedE Dt [a', a] [])
    (hcapa : capa.IsFree) (capk : CodedE Dt [k', k] []) (hcapk : capk.IsFree)
    (hsnake : ((cupk.tensor (idW [k])).comp ((idW [k]).tensor capk)).Alike (idW (Dt := Dt) [k])) :
    (bendC a a' b b' (q ++ r) ((((idW q).tensor X2).compC (tb.tensor (idW r)) (split_h1 q r k)).cast
        (split_h2 q r b) (split_h3 q r a)) cupb capa).Alike
      (((bendC a a' k k' q tb cupk capa).tensor (idW r)).compC
        ((idW q).tensor (bendC k k' b b' r X2 cupb capk)) (split_hR q r k')) := by
  have fBq : (bendC a a' k k' q tb cupk capa).IsFree :=
    (IsFree.idW _ |>.tensor (IsFree.idW _ |>.tensor hcupk)).compC _
      ((IsFree.idW _ |>.tensor (htb.tensor (IsFree.idW _))).compC _ (hcapa.tensor (IsFree.idW _ |>.tensor
        (IsFree.idW _))))
  -- the left side
  have s2 : (bendTop a b b' (q ++ r) ((((idW q).tensor X2).compC (tb.tensor (idW r)) (split_h1 q r k)).cast
      (split_h2 q r b) (split_h3 q r a)) cupb).Alike (((idW q).tensor (bendTop k b b' r X2 cupb)).comp
      (((tb.tensor (idW r)).tensor (idW [b'])).cast (tail_hT q r k b') rfl)) := by
    unfold bendTop compC
    refine Alike.trans ?_ ((Alike.comp (alike_tensor_id_comp ((idW r).tensor cupb)
      ((X2.tensor (idW [b'])).cast (bend_hZ b b' r) rfl)) (Alike.refl _)).trans
      (alike_comp_assoc _ _ _)).symm
    refine Alike.comp ((Alike.tensor (alike_idW_append q r) (Alike.refl _)).trans (alike_tensor_assoc _ _ _)) ?_
    refine (alike_cast _ _ _).trans ((Alike.tensor (alike_cast _ _ _) (Alike.refl _)).trans
      ((alike_tensor_comp_id _ _).trans (Alike.comp ?_ ?_)))
    · exact (alike_tensor_assoc _ _ _).trans (Alike.tensor (Alike.refl _) (alike_cast _ _ _).symm)
    · exact (Alike.tensor (alike_cast _ _ _) (Alike.refl _)).trans (alike_cast _ _ _).symm
  have sL : (bendC a a' b b' (q ++ r) ((((idW q).tensor X2).compC (tb.tensor (idW r)) (split_h1 q r k)).cast
        (split_h2 q r b) (split_h3 q r a)) cupb capa).Alike
      (((idW [a']).tensor ((idW q).tensor (bendTop k b b' r X2 cupb))).comp (((idW [a']).tensor
        (((tb.tensor (idW r)).tensor (idW [b'])).cast (tail_hT q r k b') rfl)).comp
          ((capa.tensor (idW ((q ++ r) ++ [b']))).cast (bend_h3 a a' b' (q ++ r)) rfl))) :=
    (alike_bendC a a' b b' (q ++ r) _ cupb capa).trans ((Alike.comp ((Alike.tensor (Alike.refl _) s2).trans
      (alike_tensor_id_comp _ _)) (Alike.refl _)).trans (alike_comp_assoc _ _ _))
  -- the right side
  have sR : (((bendC a a' k k' q tb cupk capa).tensor (idW r)).compC
        ((idW q).tensor (bendC k k' b b' r X2 cupb capk)) (split_hR q r k')).Alike
      (((idW ([a'] ++ (q ++ []))).tensor (bendTop k b b' r X2 cupb)).comp (((bendC a a' k k' q tb cupk capa).tensor (idW (([k] ++ r) ++ [b']))).comp
        (((idW q).tensor ((capk.tensor (idW (r ++ [b']))).cast (bend_h3 k k' b' r) rfl)).cast
          (tail_hX q r k k' b') rfl))) := by
    have hY : (((idW q).tensor (bendC k k' b b' r X2 cupb capk)).cast (split_hR q r k') rfl).Alike
        (((idW ([] ++ (q ++ [k']))).tensor (bendTop k b b' r X2 cupb)).comp
          (((idW q).tensor ((capk.tensor (idW (r ++ [b']))).cast (bend_h3 k k' b' r) rfl)).cast
            (tail_hX q r k k' b') rfl)) := by
      refine (alike_cast _ _ _).trans ((Alike.tensor (Alike.refl _) (alike_bendC k k' b b' r X2 cupb capk)).trans
        ((alike_tensor_id_comp _ _).trans (Alike.comp ?_ (alike_cast _ _ _).symm)))
      exact (alike_tensor_assoc _ _ _).symm.trans (Alike.tensor ((alike_idW_tensor_idW _ _).trans
        (alike_idW_of_eq (by simp))) (Alike.refl _))
    unfold compC
    refine (Alike.comp (Alike.tensor (Alike.refl _) (alike_idW_of_eq (List.append_nil r).symm)) hY).trans ?_
    refine (alike_comp_assoc _ _ _).symm.trans (Alike.comp (alike_swap_free fBq (bendTop k b b' r X2 cupb)) (Alike.refl _) |>.trans ?_)
    exact alike_comp_assoc _ _ _
  refine sL.trans (Alike.trans ?_ sR.symm)
  refine Alike.comp ((alike_tensor_assoc _ _ _).symm.trans (Alike.tensor ((alike_idW_tensor_idW _ _).trans
    (alike_idW_of_eq (by simp))) (Alike.refl _))) ?_
  exact (alike_tail_snake q r a a' k k' b' tb htb cupk capa hcapa capk hcapk hsnake).symm

end CodedE

end SymPlGH.Paper.Section14Record
