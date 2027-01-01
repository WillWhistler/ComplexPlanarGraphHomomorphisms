module

public import SymPlGH.Paper.Section14PlusPlaceCupInsertTo

/-!
# The cups of the blocks of a string placed in a front (proof of Lemma 14.36, with Lemma 14.43)

The cup of a string cut into blocks is placed as nested cups of its blocks (`Disc.insertCups`). The disc with these
cups codes into the disc followed by the cups of the blocks placed one after the other in the growing front
(`cupsAtC`, `codesTo_insertCups`), and these code into the nested cups of the blocks beside the two parts of the front
(`nestedBlocksC`, `codesTo_cupsAtC_nested`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {d : ℕ} {Dt : PTData P.R.signature d}
  {X : CompressedExpansion P.R.signature}

/-- **An expression followed by the identity of its output.** -/
theorem codesTo_comp_idL {D : CExpr P.R.signature} {k : List PlusVarKey} (F : Word) (hF : Cat.Listed F)
    (hD : ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) D = some (⟨u, v, e⟩, ps) → v = F.map X.letterOf) :
    CodesTo Dt X (Cat.plusProgram ws) D k (.comp D (idL Cat ws F)) (k ++ []) := by
  intro α u v x h
  obtain rfl := h.out_of Cat ws hD
  exact (CodesA.comp h (codesA_idL Cat ws α hF)).alike (CodedE.alike_comp_idW_right x)

/-- **The cups of blocks placed one after the other** at the position `n` of a front `F`, each at the midpoint of the
cup of the block before. -/
def cupsAtC : Word → ℕ → List Word → CExpr P.R.signature
  | F, _, [] => idL Cat ws F
  | F, n, Xw :: Xs => .comp (cupAtC Cat ws F n Xw)
      (cupsAtC (F.take n ++ (Xw ++ dualStr (plusKinds Cat ws) Xw) ++ F.drop n) (n + Xw.length) Xs)

/-- The keys of cups of blocks. -/
def cupsKeys : List Word → List PlusVarKey
  | [] => []
  | _ :: Xs => cupKeys ++ cupsKeys Xs

theorem plusVarCount_cupsAtC : ∀ (F : Word) (n : ℕ) (Bs : List Word), plusVarCount (cupsAtC Cat ws F n Bs) = 0
  | _, _, [] => plusVarCount_idL Cat ws _
  | F, n, Xw :: Xs => by
      simp only [cupsAtC, plusVarCount, plusVarCount_idL, plusVarCount_cupPorts, plusVarCount_cupsAtC _ _ Xs]

theorem cupsKeys_nil : ∀ Bs : List Word, cupsKeys Bs = []
  | [] => rfl
  | _ :: Xs => by simp [cupsKeys, cupsKeys_nil Xs]

/-- **The blocks of a string placed in a front**: the listed blocks and their duals, without colour wires. -/
def BlocksOK (Bs : List Word) : Prop :=
  ∀ Xw ∈ Bs, Cat.Listed Xw ∧ Cat.Listed (dualStr (plusKinds Cat ws) Xw) ∧ ∀ w ∈ Xw, ¬ (plusKinds Cat ws).colour w

/-- **The disc with the cups of blocks codes into the disc followed by the cups of the blocks placed in its front.** -/
theorem codesTo_insertCups (hC : CupFacts Dt X (Cat.plusProgram ws)) :
    ∀ (Bs : List Word) (Δ : Disc Letter (Section14Composite.Piece P)) (n : ℕ) (k : List PlusVarKey),
      BlocksOK Cat ws Bs → Δ.Valid (plusKinds Cat ws) → Δ.Placeable (plusKinds Cat ws) n →
      n ≤ (Δ.front (plusKinds Cat ws)).length → PiecesTyped Cat ws X (Δ.term (plusKinds Cat ws)) →
      plusVarCount (flatten Cat ws (Δ.term (plusKinds Cat ws))) = k.length →
      CodesTo Dt X (Cat.plusProgram ws) (flatten Cat ws ((Δ.insertCups (plusKinds Cat ws) n Bs).term (plusKinds Cat ws))) k
        (.comp (flatten Cat ws (Δ.term (plusKinds Cat ws))) (cupsAtC Cat ws (Δ.front (plusKinds Cat ws)) n Bs))
        (k ++ cupsKeys Bs)
  | [], Δ, n, k, _, hv, _, _, ht, _ =>
      codesTo_comp_idL Cat ws _ (disc_listed Cat ws hv ht) (disc_out Cat ws hv ht)
  | Xw :: Xs, Δ, n, k, hB, hv, hp, hn, ht, hk => by
      obtain ⟨hX, hX', hXc⟩ := hB Xw List.mem_cons_self
      have hB' : BlocksOK Cat ws Xs := fun Y hY => hB Y (List.mem_cons_of_mem _ hY)
      have hXd : Cat.Listed (WordNode.dualWord Xw) := by rw [← dualStr_eq Cat ws]; exact hX'
      obtain ⟨hp', hn'⟩ := Disc.placeable_mid Δ n Xw hv hn hp
      have hv' := Disc.valid_insertCup Δ n Xw hXc hv hp
      have ht' := Disc.piecesTyped_insertCup Cat ws Xw hX hXd Δ n ht
      have hk' : plusVarCount (flatten Cat ws ((Δ.insertCup (plusKinds Cat ws) n Xw).term (plusKinds Cat ws))) =
          k.length := by rw [Disc.plusVarCount_insertCup]; exact hk
      have IH := codesTo_insertCups hC Xs (Δ.insertCup (plusKinds Cat ws) n Xw) (n + Xw.length) k hB' hv' hp' hn' ht' hk'
      rw [Disc.front_insertCup Δ n Xw hp] at IH
      have s1 := Disc.codesTo_insertCup Cat ws hC Xw hX hX' Δ n k hv hp ht hk
      have s2 := CodesTo.comp s1 (CodesTo.refl (cupsAtC Cat ws ((Δ.front (plusKinds Cat ws)).take n ++
        (Xw ++ dualStr (plusKinds Cat ws) Xw) ++ (Δ.front (plusKinds Cat ws)).drop n) (n + Xw.length) Xs) (cupsKeys Xs)) hk'
      have s3 := codesTo_comp_assoc Cat ws (Dt := Dt) (X := X)
        (g := cupAtC Cat ws (Δ.front (plusKinds Cat ws)) n Xw) (kg := cupKeys) (kh := cupsKeys Xs)
        (h := cupsAtC Cat ws ((Δ.front (plusKinds Cat ws)).take n ++ (Xw ++ dualStr (plusKinds Cat ws) Xw) ++
          (Δ.front (plusKinds Cat ws)).drop n) (n + Xw.length) Xs) hk
        (plusVarCount_cupAtC Cat ws (Δ.front (plusKinds Cat ws)) n Xw)
      exact IH.trans (s2.trans s3)

/-! ## The nested cups of the blocks -/

/-- **The nested cups of blocks**: the cup of the first block, the nested cups of the others between its two legs. -/
def nestedBlocksC : List Word → CExpr P.R.signature
  | [] => idL Cat ws []
  | Xw :: Xs => .comp (cupC Cat ws Xw) (whC Cat ws Xw (dualStr (plusKinds Cat ws) Xw) (nestedBlocksC Xs))

/-- The keys of the nested cups of blocks. -/
def nestedKeys : List Word → List PlusVarKey
  | [] => []
  | _ :: Xs => [] ++ whKeys (nestedKeys Xs)

theorem nestedKeys_nil : ∀ Bs : List Word, nestedKeys Bs = []
  | [] => rfl
  | _ :: Xs => by simp [nestedKeys, nestedKeys_nil Xs]

theorem plusVarCount_nestedBlocksC : ∀ Bs : List Word, plusVarCount (nestedBlocksC Cat ws Bs) = 0
  | [] => plusVarCount_idL Cat ws _
  | Xw :: Xs => by
      simp only [nestedBlocksC, plusVarCount, plusVarCount_cupPorts, plusVarCount_whC, plusVarCount_nestedBlocksC Xs]

theorem CodesA.nested_in {Bs : List Word} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey}
    {u v : List (Fin P.R.letters)} {x : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) (nestedBlocksC Cat ws Bs) α ks x) : u = [] := by
  obtain ⟨_, _, z, ⟨q, he, -, -⟩, hzu, -, -⟩ := h
  rw [← hzu]
  cases Bs with
  | nil => exact (idPorts_words_both Cat ws _ he).1
  | cons Xw Xs =>
      obtain ⟨u₁, v₁, w₁, e₁, e₂, p₁, p₂, h₁, -, hE, -⟩ := expandVars_comp_inv he
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp hE
      exact (cupPorts_words Cat ws _ h₁).1

/-- **A cup placed in a front followed by nested cups between its legs** is the nested cups placed in the front. -/
theorem codesTo_cupAt_nested {N : CExpr P.R.signature} {kN : List PlusVarKey} (F Xw : Word) (m : ℕ)
    (hm : m ≤ F.length) (hF : Cat.Listed F) (hX : Cat.Listed Xw) (hX' : Cat.Listed (dualStr (plusKinds Cat ws) Xw))
    (hN : ∀ (α : PlusVarKey → Option (Fin d)) (u v : List (Fin P.R.letters)) (x : CodedE Dt u v),
      CodesA (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) N α kN x → u = [])
    (cN : plusVarCount N = kN.length) :
    CodesTo Dt X (Cat.plusProgram ws)
      (.comp (cupAtC Cat ws F m Xw) (whC Cat ws ((F.take m ++ (Xw ++ dualStr (plusKinds Cat ws) Xw) ++ F.drop m).take
        (m + Xw.length)) ((F.take m ++ (Xw ++ dualStr (plusKinds Cat ws) Xw) ++ F.drop m).drop (m + Xw.length)) N))
      (cupKeys ++ whKeys kN)
      (whC Cat ws (F.take m) (F.drop m) (.comp (cupC Cat ws Xw) (whC Cat ws Xw (dualStr (plusKinds Cat ws) Xw) N)))
      (whKeys ([] ++ whKeys kN)) := by
  intro α u v x h
  have htm : (F.take m).length = m := List.length_take_of_le hm
  have hA1 : (F.take m ++ (Xw ++ dualStr (plusKinds Cat ws) Xw) ++ F.drop m).take (m + Xw.length) = F.take m ++ Xw := by
    rw [List.append_assoc, List.take_append, htm, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.take_append_of_le_length (by simp), List.take_left]
  have hB1 : (F.take m ++ (Xw ++ dualStr (plusKinds Cat ws) Xw) ++ F.drop m).drop (m + Xw.length) =
      dualStr (plusKinds Cat ws) Xw ++ F.drop m := by
    rw [List.append_assoc, List.drop_append, htm, List.drop_of_length_le (by omega), List.nil_append,
      Nat.add_sub_cancel_left, List.drop_append_of_le_length (by simp), List.drop_left]
  obtain ⟨_, _, _, c, w, hc, hw, a1⟩ := h.comp_split (plusVarCount_cupAtC Cat ws _ _ _)
  obtain ⟨v₁, cu, hcu, hcA⟩ := hc.cupAtC_inv Cat ws hF
  obtain ⟨_, _, nb, hnb, a2⟩ := hw.whC_inv Cat ws cN
  obtain rfl := hN α _ _ nb hnb
  obtain rfl := hcu.cup_out Cat ws hX
  have hdx : dualStr (plusKinds Cat ws) Xw = WordNode.dualWord Xw := dualStr_eq Cat ws Xw
  have h1 : portLettersX Cat ws X (Section14Composite.leafPorts Cat ws Xw) ++
      ([] ++ portLettersX Cat ws X (Section14Composite.leafPorts Cat ws (dualStr (plusKinds Cat ws) Xw))) =
        (Xw ++ WordNode.dualWord Xw).map X.letterOf := by
    rw [portLettersX_leaf_listed Cat ws hX, portLettersX_leaf_listed Cat ws hX', hdx]; simp
  refine (CodesA.whC Cat ws (p := F.take m) (q := F.drop m) (CodesA.comp' hcu (CodesA.whC Cat ws hnb) h1)).alike ?_
  have hA : portLettersX Cat ws X (Section14Composite.leafPorts Cat ws (F.take m)) = (F.take m).map X.letterOf :=
    portLettersX_leaf_listed Cat ws (listedTake Cat hF m)
  have hB : portLettersX Cat ws X (Section14Composite.leafPorts Cat ws (F.drop m)) = (F.drop m).map X.letterOf :=
    portLettersX_leaf_listed Cat ws (listedDrop Cat hF m)
  refine (CodedE.alike_wh_comp _ _ _ _).trans (CodedE.Alike.trans (CodedE.Alike.comp ?_ ?_) a1)
  · exact (CodedE.alike_wh_words cu hA hB).trans hcA
  · refine (CodedE.Alike.wh _ _ (CodedE.alike_cast h1 rfl _)).trans ?_
    refine (CodedE.alike_wh_wh nb _ _ _ _).trans ?_
    refine CodedE.Alike.trans ?_ a2
    refine CodedE.alike_wh_words nb ?_ ?_
    · rw [hA1, portLettersX_leaf_append]
    · rw [hB1, portLettersX_leaf_append]

/-- **The cups of blocks placed one after the other** code into the nested cups of the blocks beside the two parts of
the front. -/
theorem codesTo_cupsAtC_nested : ∀ (Bs : List Word) (F : Word) (m : ℕ), BlocksOK Cat ws Bs → m ≤ F.length →
    Cat.Listed F →
    CodesTo Dt X (Cat.plusProgram ws) (cupsAtC Cat ws F m Bs) (cupsKeys Bs)
      (whC Cat ws (F.take m) (F.drop m) (nestedBlocksC Cat ws Bs)) (whKeys (nestedKeys Bs))
  | [], F, m, _, hm, hF => by
      intro α u v x h
      have e := h.idL_alike Cat ws hF
      refine (CodesA.whC Cat ws (p := F.take m) (q := F.drop m) (codesA_idL Cat ws α (listedNil Cat))).alike ?_
      refine ((CodedE.Alike.refl _).tensor (CodedE.alike_idW_empty_tensor _)).trans ?_
      refine (CodedE.alike_idW_tensor _ _).trans ?_
      refine (CodedE.alike_idW_congr ?_).trans e.symm
      rw [portLettersX_leaf_listed Cat ws (listedTake Cat hF m), portLettersX_leaf_listed Cat ws (listedDrop Cat hF m),
        ← List.map_append, List.take_append_drop]
  | Xw :: Xs, F, m, hB, hm, hF => by
      obtain ⟨hX, hX', -⟩ := hB Xw List.mem_cons_self
      have hB' : BlocksOK Cat ws Xs := fun Y hY => hB Y (List.mem_cons_of_mem _ hY)
      have hF1 : Cat.Listed (F.take m ++ (Xw ++ dualStr (plusKinds Cat ws) Xw) ++ F.drop m) :=
        listedAppend Cat (listedAppend Cat (listedTake Cat hF m) (listedAppend Cat hX hX')) (listedDrop Cat hF m)
      have hm1 : m + Xw.length ≤ (F.take m ++ (Xw ++ dualStr (plusKinds Cat ws) Xw) ++ F.drop m).length := by
        simp only [List.length_append, List.length_take, List.length_drop, len_dualStr]; omega
      have IH := codesTo_cupsAtC_nested Xs _ (m + Xw.length) hB' hm1 hF1
      have s1 := CodesTo.comp (CodesTo.refl (Dt := Dt) (X := X) (ws := Cat.plusProgram ws) (cupAtC Cat ws F m Xw) cupKeys)
        IH (plusVarCount_cupAtC Cat ws _ _ _)
      have s2 := codesTo_cupAt_nested Cat ws (Dt := Dt) (X := X) (N := nestedBlocksC Cat ws Xs) (kN := nestedKeys Xs)
        F Xw m hm hF hX hX' (fun α u v x hx => hx.nested_in Cat ws)
        (by rw [plusVarCount_nestedBlocksC, nestedKeys_nil]; rfl)
      exact s1.trans s2

end SymPlGH.Paper.Section14Record
