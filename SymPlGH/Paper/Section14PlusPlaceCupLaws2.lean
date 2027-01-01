module

public import SymPlGH.Paper.Section14PlusPlaceCupLaws

/-!
# A cup placed in a front moves out of the disc (proof of Lemma 14.36, with Lemma 14.43): more laws

The laws of `Disc.term_insertCup` for the constructions (C1) with legs of `Λ`, for an identity beside a composite, for
the regrouping of the identities around a cup after a wrap (C2) or a bending into the front (C3), and for a cup passing
a pairing (C3): a cup on the left of the pairing passes it as a part without variables (`alike_free_swap`), a pairing
on the left of the cup passes it since the cup acts trivially on the register (`alike_reg_swap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open scoped Kronecker

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {d : ℕ} {Dt : PTData P.R.signature d}
  {X : CompressedExpansion P.R.signature}

theorem listedTake {F : Word} (h : Cat.Listed F) (m : ℕ) : Cat.Listed (F.take m) :=
  fun a ha => h a (List.mem_of_mem_take ha)

theorem listedDrop {F : Word} (h : Cat.Listed F) (m : ℕ) : Cat.Listed (F.drop m) :=
  fun a ha => h a (List.mem_of_mem_drop ha)

theorem listedAppend {F G : Word} (hF : Cat.Listed F) (hG : Cat.Listed G) : Cat.Listed (F ++ G) :=
  fun a ha => (List.mem_append.mp ha).elim (hF a) (hG a)

theorem listedNil : Cat.Listed ([] : Word) := fun _ h => by simp at h

/-- **A cup at the end of no front**: the cup beside the identity of the empty word. -/
theorem codesTo_cupNil (Xw : Word) (m : ℕ) :
    CodesTo Dt X (Cat.plusProgram ws) (.tensor (cupC Cat ws Xw) (idL Cat ws [])) ([] ++ [])
      (.comp (idL Cat ws []) (cupAtC Cat ws [] m Xw)) ([] ++ cupKeys) := by
  intro α u v x h
  obtain ⟨_, _, _, _, cu, i0, hcu, hi0, a1⟩ := h.tensor_split (plusVarCount_cupPorts Cat ws _)
  obtain rfl := hcu.cup_in Cat ws
  have e0 := hi0.idL_alike Cat ws (listedNil Cat)
  refine (CodesA.comp' (codesA_idL Cat ws α (listedNil Cat)) (CodesA.tensor
    (codesA_idL Cat ws α (w := ([] : Word).take m) (listedTake Cat (listedNil Cat) m))
    (CodesA.tensor hcu (codesA_idL Cat ws α (w := ([] : Word).drop m) (listedDrop Cat (listedNil Cat) m))))
    (by simp)).alike ?_
  refine (CodedE.alike_comp_idW_left _).trans ((CodedE.alike_cast _ _ _).trans ?_)
  refine ((CodedE.alike_idW_congr (w' := []) (by simp)).tensor ((CodedE.Alike.refl cu).tensor
    (CodedE.alike_idW_congr (w' := []) (by simp)))).trans ?_
  refine (CodedE.alike_idW_empty_tensor _).trans ?_
  exact ((CodedE.Alike.refl cu).tensor e0.symm).trans a1

/-- **A cup between two legs of `Λ`**: the legs before the cup, the cup, the legs after it beside the rest code into
the legs beside the rest followed by the cup. -/
theorem codesTo_cupLegs {R : CExpr P.R.signature} {kr : List PlusVarKey} (Xw w Fr : Word) (m : ℕ)
    (hm : m ≤ w.length) (hw : Cat.Listed w) (hFr : Cat.Listed Fr)
    (hR : ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) R = some (⟨u, v, e⟩, ps) → v = Fr.map X.letterOf) :
    CodesTo Dt X (Cat.plusProgram ws)
      (.tensor (idL Cat ws (w.take m)) (.tensor (cupC Cat ws Xw) (.tensor (idL Cat ws (w.drop m)) R)))
      ([] ++ ([] ++ ([] ++ kr)))
      (.comp (.tensor (idL Cat ws w) R) (cupAtC Cat ws (w ++ Fr) m Xw)) (([] ++ kr) ++ cupKeys) := by
  intro α u v x h
  obtain ⟨_, _, _, _, iA, z, hiA, hz, a1⟩ := h.tensor_split (plusVarCount_idL Cat ws _)
  obtain ⟨_, _, _, _, cu, z', hcu, hz', a2⟩ := hz.tensor_split (plusVarCount_cupPorts Cat ws _)
  obtain ⟨_, _, _, _, iB, rr, hiB, hrr, a3⟩ := hz'.tensor_split (plusVarCount_idL Cat ws _)
  obtain rfl := hcu.cup_in Cat ws
  obtain rfl := hrr.out_of Cat ws hR
  have eA := hiA.idL_alike Cat ws (listedTake Cat hw m)
  have eB := hiB.idL_alike Cat ws (listedDrop Cat hw m)
  have ht : (w ++ Fr).take m = w.take m := List.take_append_of_le_length hm
  have hd : (w ++ Fr).drop m = w.drop m ++ Fr := List.drop_append_of_le_length hm
  have hL := listedAppend Cat hw hFr
  have hweq : ((w ++ Fr).take m).map X.letterOf ++ ([] ++ ((w ++ Fr).drop m).map X.letterOf) =
      w.map X.letterOf ++ Fr.map X.letterOf := by
    rw [ht, hd]; simp only [List.nil_append, List.map_append, ← List.append_assoc, ← List.map_append,
      List.take_append_drop]
  refine (CodesA.comp' (CodesA.tensor (codesA_idL Cat ws α hw) hrr) (CodesA.tensor
    (codesA_idL Cat ws α (w := (w ++ Fr).take m) (listedTake Cat hL m))
    (CodesA.tensor hcu (codesA_idL Cat ws α (w := (w ++ Fr).drop m) (listedDrop Cat hL m)))) hweq).alike ?_
  set A := (w.take m).map X.letterOf
  set B := (w.drop m).map X.letterOf
  have h1 : ((CodedE.idW (w.map X.letterOf)).tensor rr).Alike
      ((CodedE.idW A).tensor ((CodedE.idW B).tensor rr)) := by
    refine (CodedE.alike_idW_congr ?_).tensor (CodedE.Alike.refl rr) |>.trans (CodedE.alike_idW_left_merge A B rr).symm
    rw [← List.map_append, List.take_append_drop]
  have h2 : ((CodedE.idW (((w ++ Fr).take m).map X.letterOf)).tensor (cu.tensor
      (CodedE.idW (((w ++ Fr).drop m).map X.letterOf)))).Alike
        ((CodedE.idW A).tensor (cu.tensor (CodedE.idW (B ++ Fr.map X.letterOf)))) :=
    (CodedE.alike_idW_congr (by rw [ht])).tensor ((CodedE.Alike.refl cu).tensor
      (CodedE.alike_idW_congr (by rw [hd, List.map_append])))
  have s1 := h1.comp ((CodedE.alike_cast hweq rfl _).trans h2)
  have s2 := (CodedE.alike_tensor_id_comp (u := A) ((CodedE.idW B).tensor rr) (cu.tensor (CodedE.idW (B ++ Fr.map X.letterOf)))).symm
  have s3 := (CodedE.Alike.refl (CodedE.idW A)).tensor
    (((CodedE.alike_idW_empty_tensor ((CodedE.idW B).tensor rr)).symm.comp (CodedE.Alike.refl _)).trans
      (CodedE.alike_whisker cu ((CodedE.idW B).tensor rr)).symm)
  have s4 : ((CodedE.idW A).tensor (cu.tensor ((CodedE.idW B).tensor rr))).Alike x :=
    (eA.symm.tensor ((CodedE.Alike.refl cu).tensor ((eB.symm.tensor (CodedE.Alike.refl rr)).trans a3) |>.trans a2)).trans a1
  exact s1.trans (s2.trans (s3.trans s4))

/-- **The identities around a cup beside the identities of two strings** regroup into the cup placed in the longer
front. -/
theorem codesTo_whC_cupAt (Xw Y Fd Z : Word) (m : ℕ) (hY : Y.length ≤ m) (hm : m - Y.length ≤ Fd.length)
    (hLY : Cat.Listed Y) (hLF : Cat.Listed Fd) (hLZ : Cat.Listed Z) :
    CodesTo Dt X (Cat.plusProgram ws) (whC Cat ws Y Z (cupAtC Cat ws Fd (m - Y.length) Xw)) (whKeys cupKeys)
      (cupAtC Cat ws (Y ++ (Fd ++ Z)) m Xw) cupKeys := by
  intro α u v x h
  obtain ⟨_, _, y, hy, a⟩ := h.whC_inv Cat ws (plusVarCount_cupAtC Cat ws _ _ _)
  obtain ⟨v₁, cu, hcu, hcA⟩ := hy.cupAtC_inv Cat ws hLF
  have hL := listedAppend Cat hLY (listedAppend Cat hLF hLZ)
  have ht : (Y ++ (Fd ++ Z)).take m = Y ++ Fd.take (m - Y.length) := by
    rw [List.take_append, List.take_of_length_le hY, List.take_append_of_le_length hm]
  have hd : (Y ++ (Fd ++ Z)).drop m = Fd.drop (m - Y.length) ++ Z := by
    rw [List.drop_append, List.drop_of_length_le hY, List.nil_append, List.drop_append_of_le_length hm]
  refine (CodesA.tensor (codesA_idL Cat ws α (w := (Y ++ (Fd ++ Z)).take m) (listedTake Cat hL m))
    (CodesA.tensor hcu (codesA_idL Cat ws α (w := (Y ++ (Fd ++ Z)).drop m) (listedDrop Cat hL m)))).alike ?_
  refine ((CodedE.alike_idW_congr (by rw [ht, List.map_append])).tensor ((CodedE.Alike.refl cu).tensor
    (CodedE.alike_idW_congr (by rw [hd, List.map_append])))).trans ?_
  refine (CodedE.alike_wh_wh cu _ _ _ _).symm.trans ?_
  refine (CodedE.Alike.wh _ _ hcA).trans ?_
  refine (CodedE.alike_wh_words y (portLettersX_leaf_listed Cat ws hLY).symm
    (portLettersX_leaf_listed Cat ws hLZ).symm).trans a

/-- **A part on the right of a part acting trivially on the register passes it**: the part acting trivially first
and the other after is alike to the other first. -/
theorem CodedE.alike_reg_swap {n : ℕ} {S : CouponSignature n} {Dt : PTData S d} {P P' Q Q' : List (Fin n)}
    (f : CodedE Dt P P') (eg : Expr S Q Q') (hreg : ∀ ρ, RegTrivialX Dt ρ eg)
    (hperm : @wordPerm _ Dt.H Dt.grp Dt.σ Q = @wordPerm _ Dt.H Dt.grp Dt.σ Q') (a m r : List (Fin n)) :
    (((CodedE.idW a).tensor ((CodedE.idW P).tensor ((CodedE.idW m).tensor ((CodedE.free eg).tensor (CodedE.idW r))))).comp
      ((CodedE.idW a).tensor (f.tensor (CodedE.idW (m ++ (Q' ++ r)))))).Alike
    (((CodedE.idW a).tensor (f.tensor (CodedE.idW (m ++ (Q ++ r))))).comp
      ((CodedE.idW a).tensor ((CodedE.idW P').tensor ((CodedE.idW m).tensor ((CodedE.free eg).tensor (CodedE.idW r)))))) := by
  letI := Dt.grp
  have hG : (CodedE.idW m).tensor ((CodedE.free (Dt := Dt) eg).tensor (CodedE.idW r)) =
      CodedE.free (Expr.tensor (Expr.id m) (Expr.tensor eg (Expr.id r))) := by
    simp only [CodedE.idW, CodedE.tensor_free]
  have hregG : ∀ ρ, RegTrivialX Dt ρ (Expr.tensor (Expr.id (S := S) m) (Expr.tensor eg (Expr.id r))) := fun ρ =>
    regTrivialX_tensor ρ (regTrivialX_of_value_one _ rfl)
      (regTrivialX_tensor ρ (hreg _) (regTrivialX_of_value_one ρ rfl) rfl)
      (by rw [wordPerm_append, wordPerm_append, hperm])
  have hpermG : wordPerm Dt.σ (m ++ (Q ++ r)) = wordPerm Dt.σ (m ++ (Q' ++ r)) := by
    rw [wordPerm_append, wordPerm_append, wordPerm_append, wordPerm_append, hperm]
  rw [hG]
  refine (CodedE.alike_tensor_id_comp _ _).symm.trans ((CodedE.Alike.refl _).tensor ?_ |>.trans
    (CodedE.alike_tensor_id_comp _ _))
  exact (CodedE.alike_whisker f _).symm.trans (CodedE.alike_regTrivial_right f _ hpermG hregG)

/-- The letters of the cup of a listed string. -/
theorem CodesA.cup_out {Xw : Word} (hX : Cat.Listed Xw) {α : PlusVarKey → Option (Fin d)}
    {u v : List (Fin P.R.letters)} {x : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) (cupC Cat ws Xw) α [] x) :
    v = (Xw ++ WordNode.dualWord Xw).map X.letterOf :=
  h.out_of Cat ws fun _ _ _ _ he => by
    rw [(cupPorts_words Cat ws _ he).2, pws_leafPorts Xw hX]

set_option maxHeartbeats 1000000 in
/-- **A cup on the left of a pairing passes it** (the cup placed in the first part `L` of the front `L Y Y^∨ R`). -/
theorem codesTo_cupPairL {E : CExpr P.R.signature} {ke : List PlusVarKey} (Xw L Y R : Word) (m : ℕ)
    (hm : m ≤ L.length) (hLL : Cat.Listed L) (hLY : Cat.Listed (Y ++ dualStr (plusKinds Cat ws) Y)) (hLR : Cat.Listed R)
    (hLX : Cat.Listed Xw) (hLX' : Cat.Listed (dualStr (plusKinds Cat ws) Xw))
    (hE : WordsX Cat ws X E ((Y ++ dualStr (plusKinds Cat ws) Y).map X.letterOf) [])
    (cE : plusVarCount E = ke.length) :
    CodesTo Dt X (Cat.plusProgram ws)
      (.comp (cupAtC Cat ws (L ++ Y ++ dualStr (plusKinds Cat ws) Y ++ R) m Xw)
        (.tensor (idL Cat ws (L.take m ++ (Xw ++ dualStr (plusKinds Cat ws) Xw) ++ L.drop m)) (.tensor E (idL Cat ws R))))
      (cupKeys ++ ([] ++ (ke ++ [])))
      (.comp (.tensor (idL Cat ws L) (.tensor E (idL Cat ws R))) (cupAtC Cat ws (L ++ R) m Xw))
      (([] ++ (ke ++ [])) ++ cupKeys) := by
  intro α u v x h
  have hLYl : Cat.Listed Y := fun b hb => hLY b (List.mem_append_left _ hb)
  have hLdY : Cat.Listed (dualStr (plusKinds Cat ws) Y) := fun b hb => hLY b (List.mem_append_right _ hb)
  have hFd : Cat.Listed (L ++ Y ++ dualStr (plusKinds Cat ws) Y ++ R) :=
    listedAppend Cat (listedAppend Cat (listedAppend Cat hLL hLYl) hLdY) hLR
  have hL' : Cat.Listed (L.take m ++ (Xw ++ dualStr (plusKinds Cat ws) Xw) ++ L.drop m) :=
    listedAppend Cat (listedAppend Cat (listedTake Cat hLL m) (listedAppend Cat hLX hLX')) (listedDrop Cat hLL m)
  obtain ⟨_, _, _, c, pp', hc, hpp', a1⟩ := h.comp_split (plusVarCount_cupAtC Cat ws _ _ _)
  obtain ⟨v₁, cu, hcu, hcA⟩ := hc.cupAtC_inv Cat ws hFd
  obtain ⟨_, _, _, _, iL', z, hiL', hz, a2⟩ := hpp'.tensor_split (plusVarCount_idL Cat ws _)
  obtain ⟨_, _, _, _, pe, iR, hpe, hiR, a3⟩ := hz.tensor_split cE
  obtain ⟨u₂, v₂, ec, -, hecA⟩ := CodesA.free_split (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) hcu
  obtain ⟨hu₂, hv₂, -⟩ := id hecA
  subst hu₂ hv₂
  obtain ⟨rfl, rfl⟩ := hpe.wordsX Cat ws hE
  obtain rfl := hcu.cup_out Cat ws hLX
  have eL' := hiL'.idL_alike Cat ws hL'
  have eR := hiR.idL_alike Cat ws hLR
  have hdx : dualStr (plusKinds Cat ws) Xw = WordNode.dualWord Xw := dualStr_eq Cat ws Xw
  have hFt : (L ++ Y ++ dualStr (plusKinds Cat ws) Y ++ R).take m = L.take m := by
    simp only [List.append_assoc]; exact List.take_append_of_le_length hm
  have hFdr : (L ++ Y ++ dualStr (plusKinds Cat ws) Y ++ R).drop m =
      L.drop m ++ (Y ++ dualStr (plusKinds Cat ws) Y ++ R) := by
    simp only [List.append_assoc]; exact List.drop_append_of_le_length hm
  have hLHS : (c.comp pp').Alike
      (((CodedE.idW ((L.take m).map X.letterOf)).tensor ((CodedE.free (Dt := Dt) ec).tensor (CodedE.idW (((L.drop m).map X.letterOf) ++ (((Y ++ dualStr (plusKinds Cat ws) Y).map X.letterOf) ++ (R.map X.letterOf)))))).comp
        ((CodedE.idW ((L.take m).map X.letterOf)).tensor ((CodedE.idW ((Xw ++ WordNode.dualWord Xw).map X.letterOf)).tensor
          ((CodedE.idW ((L.drop m).map X.letterOf)).tensor (pe.tensor (CodedE.idW (R.map X.letterOf))))))) := by
    refine CodedE.Alike.comp (hcA.symm.trans ((CodedE.alike_idW_congr (by rw [hFt])).tensor
      (hecA.symm.tensor (CodedE.alike_idW_congr (by rw [hFdr]; simp))))) ?_
    refine (((CodedE.Alike.refl iL').tensor a3).trans a2).symm.trans ?_
    refine (eL'.tensor ((CodedE.Alike.refl pe).tensor eR)).trans ?_
    refine ((CodedE.alike_idW_congr (w' := (L.take m).map X.letterOf ++ ((Xw ++ WordNode.dualWord Xw).map X.letterOf ++
      (L.drop m).map X.letterOf)) (by rw [hdx]; simp)).tensor (CodedE.Alike.refl _)).trans ?_
    exact (CodedE.alike_idW_left_merge ((L.take m).map X.letterOf) (_ ++ ((L.drop m).map X.letterOf)) _).symm.trans
      ((CodedE.Alike.refl _).tensor (CodedE.alike_idW_left_merge _ ((L.drop m).map X.letterOf) _).symm)
  have hLR' := listedAppend Cat hLL hLR
  have hw : ((L ++ R).take m).map X.letterOf ++ ([] ++ ((L ++ R).drop m).map X.letterOf) =
      L.map X.letterOf ++ ([] ++ R.map X.letterOf) := by
    rw [List.take_append_of_le_length hm, List.drop_append_of_le_length hm]
    simp only [List.nil_append, List.map_append, ← List.append_assoc, ← List.map_append, List.take_append_drop]
  refine (CodesA.comp' (CodesA.tensor (codesA_idL Cat ws α hLL) (CodesA.tensor hpe (codesA_idL Cat ws α hLR)))
    (CodesA.tensor (codesA_idL Cat ws α (w := (L ++ R).take m) (listedTake Cat hLR' m))
      (CodesA.tensor hcu (codesA_idL Cat ws α (w := (L ++ R).drop m) (listedDrop Cat hLR' m)))) hw).alike ?_
  have hRHS := CodedE.Alike.comp
    (((CodedE.alike_idW_congr (by rw [← List.map_append, List.take_append_drop])).tensor
        (CodedE.Alike.refl (pe.tensor (CodedE.idW (R.map X.letterOf))))).trans
      ((CodedE.alike_idW_left_merge ((L.take m).map X.letterOf) ((L.drop m).map X.letterOf) _).symm.trans ((CodedE.Alike.refl _).tensor
        (CodedE.alike_idW_empty_tensor _).symm)))
    ((CodedE.alike_cast hw rfl _).trans ((CodedE.alike_idW_congr (by rw [List.take_append_of_le_length hm])).tensor
      (hecA.symm.tensor (CodedE.alike_idW_congr (by rw [List.drop_append_of_le_length hm]; simp)))))
  exact hRHS.trans ((CodedE.alike_free_swap ec pe ((L.take m).map X.letterOf) ((L.drop m).map X.letterOf) (R.map X.letterOf)).symm.trans (hLHS.symm.trans a1))

set_option maxHeartbeats 1000000 in
/-- **A pairing on the left of a cup is passed by it** (the cup placed in the last part `R` of the front
`L Y Y^∨ R`), the cups acting trivially on the register. -/
theorem codesTo_cupPairR (hC : CupFacts Dt X (Cat.plusProgram ws)) {E : CExpr P.R.signature} {ke : List PlusVarKey}
    (Xw L Y R : Word) (m : ℕ) (hm : L.length ≤ m) (hLL : Cat.Listed L)
    (hLY : Cat.Listed (Y ++ dualStr (plusKinds Cat ws) Y)) (hLR : Cat.Listed R)
    (hLX : Cat.Listed Xw) (hLX' : Cat.Listed (dualStr (plusKinds Cat ws) Xw))
    (hE : WordsX Cat ws X E ((Y ++ dualStr (plusKinds Cat ws) Y).map X.letterOf) [])
    (cE : plusVarCount E = ke.length) :
    CodesTo Dt X (Cat.plusProgram ws)
      (.comp (cupAtC Cat ws (L ++ Y ++ dualStr (plusKinds Cat ws) Y ++ R) (m + 2 * Y.length) Xw)
        (.tensor (idL Cat ws L) (.tensor E (idL Cat ws (R.take (m - L.length) ++
          (Xw ++ dualStr (plusKinds Cat ws) Xw) ++ R.drop (m - L.length))))))
      (cupKeys ++ ([] ++ (ke ++ [])))
      (.comp (.tensor (idL Cat ws L) (.tensor E (idL Cat ws R))) (cupAtC Cat ws (L ++ R) m Xw))
      (([] ++ (ke ++ [])) ++ cupKeys) := by
  intro α u v x h
  have hLYl : Cat.Listed Y := fun b hb => hLY b (List.mem_append_left _ hb)
  have hLdY : Cat.Listed (dualStr (plusKinds Cat ws) Y) := fun b hb => hLY b (List.mem_append_right _ hb)
  have hFd : Cat.Listed (L ++ Y ++ dualStr (plusKinds Cat ws) Y ++ R) :=
    listedAppend Cat (listedAppend Cat (listedAppend Cat hLL hLYl) hLdY) hLR
  have hR' : Cat.Listed (R.take (m - L.length) ++ (Xw ++ dualStr (plusKinds Cat ws) Xw) ++ R.drop (m - L.length)) :=
    listedAppend Cat (listedAppend Cat (listedTake Cat hLR _) (listedAppend Cat hLX hLX')) (listedDrop Cat hLR _)
  obtain ⟨_, _, _, c, pp', hc, hpp', a1⟩ := h.comp_split (plusVarCount_cupAtC Cat ws _ _ _)
  obtain ⟨v₁, cu, hcu, hcA⟩ := hc.cupAtC_inv Cat ws hFd
  obtain ⟨_, _, _, _, iL, z, hiL, hz, a2⟩ := hpp'.tensor_split (plusVarCount_idL Cat ws _)
  obtain ⟨_, _, _, _, pe, iR, hpe, hiR, a3⟩ := hz.tensor_split cE
  obtain ⟨u₂, v₂, ec, hec, hecA⟩ := CodesA.free_split (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) hcu
  obtain ⟨hu₂, hv₂, -⟩ := id hecA
  subst hu₂ hv₂
  obtain ⟨rfl, rfl⟩ := hpe.wordsX Cat ws hE
  obtain rfl := hcu.cup_out Cat ws hLX
  obtain ⟨hreg, hperm⟩ := cupPorts_facts Cat ws hC _ hec
  have eL := hiL.idL_alike Cat ws hLL
  have eR := hiR.idL_alike Cat ws hR'
  have hdx : dualStr (plusKinds Cat ws) Xw = WordNode.dualWord Xw := dualStr_eq Cat ws Xw
  have hlen : (L ++ Y ++ dualStr (plusKinds Cat ws) Y).length ≤ m + 2 * Y.length := by
    simp only [List.length_append, len_dualStr]; omega
  have hsub : m + 2 * Y.length - (L ++ Y ++ dualStr (plusKinds Cat ws) Y).length = m - L.length := by
    simp only [List.length_append, len_dualStr]; omega
  have hFt : (L ++ Y ++ dualStr (plusKinds Cat ws) Y ++ R).take (m + 2 * Y.length) =
      L ++ (Y ++ dualStr (plusKinds Cat ws) Y ++ R.take (m - L.length)) := by
    rw [List.take_append, List.take_of_length_le hlen, hsub]; simp
  have hFdr : (L ++ Y ++ dualStr (plusKinds Cat ws) Y ++ R).drop (m + 2 * Y.length) = R.drop (m - L.length) := by
    rw [List.drop_append, List.drop_of_length_le hlen, List.nil_append, hsub]
  have hLHS : (c.comp pp').Alike
      (((CodedE.idW (L.map X.letterOf)).tensor ((CodedE.idW ((Y ++ dualStr (plusKinds Cat ws) Y).map X.letterOf)).tensor
        ((CodedE.idW ((R.take (m - L.length)).map X.letterOf)).tensor ((CodedE.free (Dt := Dt) ec).tensor
          (CodedE.idW ((R.drop (m - L.length)).map X.letterOf)))))).comp
        ((CodedE.idW (L.map X.letterOf)).tensor (pe.tensor (CodedE.idW ((R.take (m - L.length)).map X.letterOf ++
          ((Xw ++ WordNode.dualWord Xw).map X.letterOf ++ (R.drop (m - L.length)).map X.letterOf)))))) := by
    refine CodedE.Alike.comp ?_ ?_
    · refine hcA.symm.trans (((CodedE.alike_idW_congr (w' := L.map X.letterOf ++
        ((Y ++ dualStr (plusKinds Cat ws) Y).map X.letterOf ++ (R.take (m - L.length)).map X.letterOf))
          (by rw [hFt]; simp)).tensor (hecA.symm.tensor (CodedE.alike_idW_congr (by rw [hFdr])))).trans ?_)
      exact (CodedE.alike_idW_left_merge _ _ _).symm.trans
        ((CodedE.Alike.refl _).tensor (CodedE.alike_idW_left_merge _ _ _).symm)
    · refine (((CodedE.Alike.refl iL).tensor a3).trans a2).symm.trans ?_
      exact eL.tensor ((CodedE.Alike.refl pe).tensor (eR.trans (CodedE.alike_idW_congr (by rw [hdx]; simp))))
  have hLR' := listedAppend Cat hLL hLR
  have ht2 : (L ++ R).take m = L ++ R.take (m - L.length) := by
    rw [List.take_append, List.take_of_length_le hm]
  have hd2 : (L ++ R).drop m = R.drop (m - L.length) := by
    rw [List.drop_append, List.drop_of_length_le hm, List.nil_append]
  have hw : ((L ++ R).take m).map X.letterOf ++ ([] ++ ((L ++ R).drop m).map X.letterOf) =
      L.map X.letterOf ++ ([] ++ R.map X.letterOf) := by
    rw [ht2, hd2]
    simp only [List.nil_append, List.map_append, List.append_assoc, ← List.map_append, List.take_append_drop]
  refine (CodesA.comp' (CodesA.tensor (codesA_idL Cat ws α hLL) (CodesA.tensor hpe (codesA_idL Cat ws α hLR)))
    (CodesA.tensor (codesA_idL Cat ws α (w := (L ++ R).take m) (listedTake Cat hLR' m))
      (CodesA.tensor hcu (codesA_idL Cat ws α (w := (L ++ R).drop m) (listedDrop Cat hLR' m)))) hw).alike ?_
  have hRHS := CodedE.Alike.comp
    ((CodedE.Alike.refl (CodedE.idW (L.map X.letterOf))).tensor ((CodedE.Alike.refl pe).tensor
      (CodedE.alike_idW_congr (w' := (R.take (m - L.length)).map X.letterOf ++ ([] ++ (R.drop (m - L.length)).map X.letterOf))
        (by rw [List.nil_append, ← List.map_append, List.take_append_drop]))))
    ((CodedE.alike_cast hw rfl _).trans (((CodedE.alike_idW_congr (by rw [ht2, List.map_append])).tensor
      (hecA.symm.tensor (CodedE.alike_idW_congr (by rw [hd2])))).trans
        ((CodedE.alike_idW_left_merge _ _ _).symm.trans ((CodedE.Alike.refl _).tensor
          (CodedE.alike_idW_empty_tensor _).symm))))
  exact hRHS.trans ((CodedE.alike_reg_swap pe ec hreg hperm _ _ _).symm.trans (hLHS.symm.trans a1))

set_option maxHeartbeats 1000000 in
/-- **A cup between the two legs of a bend**: the bend wrapping the new bend codes into the bend followed by the cup. -/
theorem codesTo_cupBend (Xw Y : Word) (hLX : Cat.Listed Xw) (hLY : Cat.Listed Y)
    (hLdY : Cat.Listed (dualStr (plusKinds Cat ws) Y)) :
    CodesTo Dt X (Cat.plusProgram ws) (wrapStepC Cat ws Y (cupC Cat ws Xw)) (wrapKeys [])
      (.comp (cupC Cat ws Y) (cupAtC Cat ws (Y ++ dualStr (plusKinds Cat ws) Y) Y.length Xw)) ([] ++ cupKeys) := by
  intro α u v x h
  obtain ⟨_, _, _, y1, z1, hy1, hz1, a1⟩ := h.comp_split
    (by simp [plusVarCount, plusVarCount_idL, plusVarCount_cupPorts])
  obtain ⟨_, _, _, _, i0, cuY, hi0, hcuY, a2⟩ := hy1.tensor_split (plusVarCount_idL Cat ws _)
  obtain ⟨_, _, _, y2, z2, hy2, hz2, a3⟩ := hz1.comp_split (by simp [plusVarCount, plusVarCount_idL])
  obtain ⟨_, _, _, _, iY, idY, hiY, hidY, a4⟩ := hy2.tensor_split (plusVarCount_idL Cat ws _)
  obtain ⟨_, _, cuX, hcuX, a5⟩ := hz2.whC_inv Cat ws (plusVarCount_cupPorts Cat ws _)
  obtain rfl := hcuY.cup_in Cat ws
  obtain rfl := hcuY.cup_out Cat ws hLY
  obtain rfl := hcuX.cup_in Cat ws
  have e0 := hi0.idL_alike Cat ws (listedNil Cat)
  have hy2id : y2.Alike (CodedE.idW (Y.map X.letterOf ++ (dualStr (plusKinds Cat ws) Y).map X.letterOf)) :=
    a4.symm.trans (((hiY.idL_alike Cat ws hLY).tensor (hidY.idL_alike Cat ws hLdY)).trans
      (CodedE.alike_idW_tensor _ _))
  obtain ⟨-, hv, -⟩ := id hy2id
  subst hv
  have hdy : dualStr (plusKinds Cat ws) Y = WordNode.dualWord Y := dualStr_eq Cat ws Y
  have hw : ((Y ++ dualStr (plusKinds Cat ws) Y).take Y.length).map X.letterOf ++
      ([] ++ ((Y ++ dualStr (plusKinds Cat ws) Y).drop Y.length).map X.letterOf) =
        (Y ++ WordNode.dualWord Y).map X.letterOf := by
    rw [List.take_left, List.drop_left, hdy]; simp
  have hLd := listedAppend Cat hLY hLdY
  refine (CodesA.comp' hcuY (CodesA.tensor
    (codesA_idL Cat ws α (w := (Y ++ dualStr (plusKinds Cat ws) Y).take Y.length) (listedTake Cat hLd _))
    (CodesA.tensor hcuX (codesA_idL Cat ws α (w := (Y ++ dualStr (plusKinds Cat ws) Y).drop Y.length)
      (listedDrop Cat hLd _)))) hw).alike ?_
  have hx : cuY.Alike y1 := ((CodedE.alike_idW_empty_tensor cuY).symm.trans (e0.symm.tensor (CodedE.Alike.refl cuY))).trans a2
  have hT : ((CodedE.idW (((Y ++ dualStr (plusKinds Cat ws) Y).take Y.length).map X.letterOf)).tensor
      (cuX.tensor (CodedE.idW (((Y ++ dualStr (plusKinds Cat ws) Y).drop Y.length).map X.letterOf)))).Alike z2 := by
    refine ((CodedE.alike_idW_congr (by rw [List.take_left])).tensor ((CodedE.Alike.refl cuX).tensor
      (CodedE.alike_idW_congr (by rw [List.drop_left])))).trans ?_
    exact (CodedE.alike_wh_words cuX (portLettersX_leaf_listed Cat ws hLY).symm
      (portLettersX_leaf_listed Cat ws hLdY).symm).trans a5
  have hy : _ := ((CodedE.alike_cast hw rfl _).trans hT).trans ((CodedE.alike_comp_idW_left z2).symm.trans
    ((hy2id.symm.comp (CodedE.Alike.refl z2)).trans a3))
  exact (hx.comp hy).trans a1

end SymPlGH.Paper.Section14Record
