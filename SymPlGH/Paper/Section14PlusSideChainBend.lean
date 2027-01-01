module

public import SymPlGH.Paper.Section14PlusSideChainMoves

/-!
# The reader of a bent transport moves to the dual current (proof of Lemma 14.36, with Lemma 14.43)

A map `z : Y b → a Y` with its two current legs bent (`CodedE.bendC`: the cup of `b` beside `Y`, then `z` beside
`b^∨`, then the cap of `a` beside `Y b^∨`) is `a^∨ Y → Y b^∨`. When `z` ends with a reader of `a` with a prescribed
code, the name carried across the cap (the reader of `a` before the cap is the reader of `a^∨` before it with the same
code) and the bimodule laws move the reader to the dual current `a^∨` before the bent map (`alike_bendC_read`).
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

theorem bend_h2 (a' b b' : Fin n) (Y : List (Fin n)) : [a'] ++ ((Y ++ [b]) ++ [b']) = [a'] ++ (Y ++ [b, b']) := by
  simp

theorem bend_h3 (a a' b' : Fin n) (Y : List (Fin n)) : [a', a] ++ (Y ++ [b']) = [a'] ++ (([a] ++ Y) ++ [b']) := by
  simp

theorem bend_hZ (b b' : Fin n) (Y : List (Fin n)) : (Y ++ [b]) ++ [b'] = Y ++ [b, b'] := by simp

/-- **A map with its two current legs bent**: `z : Y b → a Y` becomes `a^∨ Y → Y b^∨`. -/
def bendC (a a' b b' : Fin n) (Y : List (Fin n)) (z : CodedE Dt (Y ++ [b]) ([a] ++ Y)) (cup : CodedE Dt [] [b, b'])
    (cap : CodedE Dt [a', a] []) : CodedE Dt ([a'] ++ (Y ++ [])) ([] ++ (Y ++ [b'])) :=
  ((idW [a']).tensor ((idW Y).tensor cup)).compC
    (((idW [a']).tensor (z.tensor (idW [b']))).compC (cap.tensor ((idW Y).tensor (idW [b']))) (bend_h3 a a' b' Y))
    (bend_h2 a' b b' Y)

/-- The part of a bent map beside the dual current: the cup, then the map. -/
def bendTop (a b b' : Fin n) (Y : List (Fin n)) (z : CodedE Dt (Y ++ [b]) ([a] ++ Y)) (cup : CodedE Dt [] [b, b']) :
    CodedE Dt (Y ++ []) (([a] ++ Y) ++ [b']) :=
  ((idW Y).tensor cup).compC (z.tensor (idW [b'])) (bend_hZ b b' Y)

variable (a a' b b' : Fin n) (Y : List (Fin n))

/-- **A bent map is the part beside the dual current, then the cap.** -/
theorem alike_bendC (z : CodedE Dt (Y ++ [b]) ([a] ++ Y)) (cup : CodedE Dt [] [b, b']) (cap : CodedE Dt [a', a] []) :
    (bendC a a' b b' Y z cup cap).Alike
      (((idW [a']).tensor (bendTop a b b' Y z cup)).comp
        ((cap.tensor (idW (Y ++ [b']))).cast (bend_h3 a a' b' Y) rfl)) := by
  unfold bendC compC bendTop compC
  have hL2 : (((idW (Dt := Dt) [a']).tensor (z.tensor (idW [b']))).comp
      ((cap.tensor ((idW Y).tensor (idW [b']))).cast (bend_h3 a a' b' Y) rfl)).cast (bend_h2 a' b b' Y) rfl
      |>.Alike (((idW [a']).tensor ((z.tensor (idW [b'])).cast (bend_hZ b b' Y) rfl)).comp
        ((cap.tensor (idW (Y ++ [b']))).cast (bend_h3 a a' b' Y) rfl)) := by
    refine (alike_cast _ _ _).trans (Alike.comp (Alike.tensor (Alike.refl _) (alike_cast _ _ _).symm) ?_)
    refine (alike_cast _ _ _).trans (Alike.trans ?_ (alike_cast _ _ _).symm)
    exact Alike.tensor (Alike.refl _) (alike_idW_tensor_idW _ _)
  refine (Alike.comp (Alike.refl _) hL2).trans ((alike_comp_assoc _ _ _).symm.trans ?_)
  exact Alike.comp (alike_tensor_id_comp _ _).symm (Alike.refl _)


theorem alike_idW_of_eq {u v : List (Fin n)} (h : u = v) : (idW (Dt := Dt) u).Alike (idW v) := by
  subst h
  exact Alike.refl _

/-- **The reader of a bent map moves to the dual current**: a map `z` followed by a reader of `a` with the code `o`,
bent, is the reader of `a^∨` with the code `o` followed by the bent map `z`, when the name is carried across the cap
of `a` (`hmate`), the part of the bent map beside the dual current commutes with the left action and keeps the
permutation of its words. -/
theorem alike_bendC_read (hB : Dt.ReaderLaws) (z : CodedE Dt (Y ++ [b]) ([a] ++ Y)) (cup : CodedE Dt [] [b, b'])
    (cap : CodedE Dt [a', a] []) (o : Option (Fin d))
    (hmate : (((idW [a']).tensor (rdC a o)).comp cap).Alike (((rdC a' o).tensor (idW [a])).comp cap))
    (hZ : (bendTop a b b' Y z cup).LC)
    (hperm : wordPerm Dt.σ (Y ++ []) = wordPerm Dt.σ (([a] ++ Y) ++ [b'])) :
    (bendC a a' b b' Y (z.comp ((rdC a o).tensor (idW Y))) cup cap).Alike
      (((rdC a' o).tensor (idW (Y ++ []))).comp (bendC a a' b b' Y z cup cap)) := by
  set R : CodedE Dt ([a] ++ Y) ([a] ++ Y) := (rdC a o).tensor (idW Y) with hR
  set T := bendTop a b b' Y z cup with hT
  set L3 : CodedE Dt ([a'] ++ (([a] ++ Y) ++ [b'])) ([] ++ (Y ++ [b'])) :=
    (cap.tensor (idW (Y ++ [b']))).cast (bend_h3 a a' b' Y) rfl with hL3
  -- the map followed by the reader, beside the dual current
  have h2 : (bendTop a b b' Y (z.comp R) cup).Alike (T.comp (R.tensor (idW [b']))) := by
    unfold bendTop compC
    rw [hT]
    unfold bendTop compC
    refine (Alike.comp (Alike.refl _) ((alike_cast _ _ _).trans ((alike_tensor_comp_id _ _).trans
      (Alike.comp (alike_cast (bend_hZ b b' Y) rfl _).symm (Alike.refl _))))).trans ?_
    exact (alike_comp_assoc _ _ _).symm
  have h3 : (bendC a a' b b' Y (z.comp R) cup cap).Alike
      (((idW [a']).tensor T).comp (((idW [a']).tensor (R.tensor (idW [b']))).comp L3)) :=
    (alike_bendC a a' b b' Y _ cup cap).trans ((Alike.comp ((Alike.tensor (Alike.refl _) h2).trans
      (alike_tensor_id_comp _ _)) (Alike.refl _)).trans (alike_comp_assoc _ _ _))
  -- the reader carried across the cap
  have hW : ((rdC a' o).tensor (idW (([a] ++ Y) ++ [b']))).Alike
      (((rdC (Dt := Dt) a' o).tensor (idW [a])).tensor (idW (Y ++ [b']))) :=
    (Alike.tensor (Alike.refl _) ((alike_idW_of_eq (by simp)).trans (alike_idW_tensor_idW _ _).symm)).trans
      (alike_tensor_assoc _ _ _).symm
  have hA : ((idW [a']).tensor (R.tensor (idW [b']))).Alike
      (((idW (Dt := Dt) [a']).tensor (rdC a o)).tensor (idW (Y ++ [b']))) :=
    (Alike.tensor (Alike.refl _) ((alike_tensor_assoc _ _ _).trans
      (Alike.tensor (Alike.refl _) (alike_idW_tensor_idW _ _)))).trans (alike_tensor_assoc _ _ _).symm
  have h4 : (((idW [a']).tensor (R.tensor (idW [b']))).comp L3).Alike
      (((rdC a' o).tensor (idW (([a] ++ Y) ++ [b']))).comp L3) := by
    refine (Alike.comp hA (alike_cast _ _ _)).trans ?_
    refine (alike_tensor_comp_id _ _).symm.trans ?_
    refine (Alike.tensor hmate (Alike.refl _)).trans ?_
    refine (alike_tensor_comp_id _ _).trans ?_
    exact (Alike.comp hW (alike_cast _ _ _)).symm
  -- the reader moves before the part beside the dual current
  have h5 : (((idW [a']).tensor T).comp ((rdC a' o).tensor (idW (([a] ++ Y) ++ [b'])))).Alike
      (((rdC a' o).tensor (idW (Y ++ []))).comp ((idW [a']).tensor T)) :=
    (alike_whisker _ _).symm.trans (alike_bimod _ _ (RL.rdC hB a' o) hZ hperm)
  refine (h3.trans (Alike.comp (Alike.refl _) h4)).trans ?_
  refine (alike_comp_assoc _ _ _).symm.trans ?_
  refine (Alike.comp h5 (Alike.refl _)).trans ?_
  refine (alike_comp_assoc _ _ _).trans ?_
  exact Alike.comp (Alike.refl _) (alike_bendC a a' b b' Y z cup cap).symm

end CodedE

end SymPlGH.Paper.Section14Record
