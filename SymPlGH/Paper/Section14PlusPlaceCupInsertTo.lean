module

public import SymPlGH.Paper.Section14PlusPlaceCupInsert

/-!
# A cup placed in a front moves out of the disc: the induction (proof of Lemma 14.36, with Lemma 14.43)

**The disc with a cup pushed into its family codes into the disc followed by the cup placed in its front**
(`Disc.codesTo_insertCup`, `Body.codesTo_insertCup`), by induction on the disc along `Disc.insertCup`, with the laws
of the cups at the ends of a front, in the factors of a juxtaposition, beside the identities of a wrap or of a bending,
past a pairing, and between the legs of a bend; the cups act trivially on the register.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {d : ℕ} {Dt : PTData P.R.signature d}
  {X : CompressedExpansion P.R.signature}

set_option maxHeartbeats 4000000 in
mutual
/-- **The disc with a cup pushed into its family codes into the disc followed by the cup placed in its front.** -/
theorem Disc.codesTo_insertCup (hC : CupFacts Dt X (Cat.plusProgram ws)) (Xw : Word) (hX : Cat.Listed Xw)
    (hX' : Cat.Listed (dualStr (plusKinds Cat ws) Xw)) :
    ∀ (Δ : Disc Letter (Section14Composite.Piece P)) (n : ℕ) (k : List PlusVarKey), Δ.Valid (plusKinds Cat ws) →
      Δ.Placeable (plusKinds Cat ws) n → PiecesTyped Cat ws X (Δ.term (plusKinds Cat ws)) →
      plusVarCount (flatten Cat ws (Δ.term (plusKinds Cat ws))) = k.length →
      CodesTo Dt X (Cat.plusProgram ws) (flatten Cat ws ((Δ.insertCup (plusKinds Cat ws) n Xw).term (plusKinds Cat ws))) k
        (.comp (flatten Cat ws (Δ.term (plusKinds Cat ws))) (cupAtC Cat ws (Δ.front (plusKinds Cat ws)) n Xw))
        (k ++ cupKeys)
  | Δ, n, k, hv, hp, ht, hk => by
      have hout := disc_out Cat ws hv ht
      have hlist := disc_listed Cat ws hv ht
      have start : n = 0 → CodesTo Dt X (Cat.plusProgram ws)
          (flatten Cat ws (Disc.term (plusKinds Cat ws) (.local Δ.port none (.disc (.bend Xw) (.disc Δ .nil))))) k
          (.comp (flatten Cat ws (Δ.term (plusKinds Cat ws))) (cupAtC Cat ws (Δ.front (plusKinds Cat ws)) n Xw))
          (k ++ cupKeys) := fun h0 => by
        subst h0
        exact (codesTo_cupStart Cat ws Xw _ hlist hout hk).of_keys (by simp) rfl
      have fin : (Δ.front (plusKinds Cat ws)).length ≤ n → CodesTo Dt X (Cat.plusProgram ws)
          (flatten Cat ws (Disc.term (plusKinds Cat ws) (.local Δ.port none (.disc Δ (.disc (.bend Xw) .nil))))) k
          (.comp (flatten Cat ws (Δ.term (plusKinds Cat ws))) (cupAtC Cat ws (Δ.front (plusKinds Cat ws)) n Xw))
          (k ++ cupKeys) := fun h1 =>
        (codesTo_cupEnd Cat ws hC Xw _ n h1 hlist hout hk).of_keys (by simp) rfl
      match Δ, hv, hp, ht, hk with
      | .local p lam b, hv, hp, ht, hk =>
          unfold Disc.insertCup
          split_ifs with h0 h1
          · exact start h0
          · exact fin h1
          · have hb : Body.Placeable (plusKinds Cat ws) b n := by
              rcases hp with h' | h' | h'
              · exact absurd h' h0
              · exact absurd h' h1
              · exact h'
            cases lam with
            | none => exact Body.codesTo_insertCup hC Xw hX hX' b n k hv.1 hb ht hk
            | some l =>
                simp only [Disc.term, plusVarCount_flatten_comp] at hk
                obtain ⟨kl, kb, rfl, hkl, hkb⟩ := keys_split hk
                have IH := Body.codesTo_insertCup hC Xw hX hX' b n kb hv.1 hb ht.comp_right hkb.symm
                exact (CodesTo.comp (CodesTo.refl (flatten Cat ws l) kl) IH hkl.symm).trans
                  ((codesTo_comp_assoc' Cat ws hkl.symm hkb.symm).of_keys rfl (by simp))
      | .wrap p Y chi dd, hv, hp, ht, hk =>
          unfold Disc.insertCup
          split_ifs with h0 h1
          · exact start h0
          · exact fin h1
          · obtain ⟨hY, hd, hpd⟩ : Y.length ≤ n ∧ n ≤ Y.length + (Disc.front (plusKinds Cat ws) dd).length ∧
                Disc.Placeable (plusKinds Cat ws) dd (n - Y.length) := by
              rcases hp with h' | h' | h'
              · exact absurd h' h0
              · exact absurd h' h1
              · exact h'
            have htd := ht.comp_right.comp_right.tensor_right.tensor_left
            have hLY : Cat.Listed Y := ht.2 Y (by simp [Disc.term, Term.idents])
            have hLdY : Cat.Listed (dualStr (plusKinds Cat ws) Y) :=
              ht.2 _ (by simp [Disc.term, Term.idents])
            have hLd := disc_listed Cat ws hv.1 htd
            simp only [Disc.term, plusVarCount_flatten_comp, plusVarCount_flatten_tensor, plusVarCount_flatten_cup,
              plusVarCount_flatten_ident, zero_add, add_zero] at hk
            obtain ⟨kc, kd, rfl, hkc, hkd⟩ := keys_split hk
            have IH := Disc.codesTo_insertCup hC Xw hX hX' dd (n - Y.length) kd hv.1 hpd htd hkd.symm
            have cD : plusVarCount (flatten Cat ws (Disc.term (plusKinds Cat ws) dd)) = kd.length := hkd.symm
            have cI : plusVarCount (flatten Cat ws ((dd.insertCup (plusKinds Cat ws) (n - Y.length) Xw).term
                (plusKinds Cat ws))) = kd.length := by rw [Disc.plusVarCount_insertCup]; exact hkd.symm
            have c0 : plusVarCount (flatten Cat ws (.tensor (.ident p) (.atom ((plusKinds Cat ws).cup Y)))) =
                ([] ++ [] : List PlusVarKey).length := by simp
            have c1 : plusVarCount (flatten Cat ws (.tensor chi (.ident (dualStr (plusKinds Cat ws) Y)))) =
                (kc ++ [] : List PlusVarKey).length := by simp [hkc]
            have s1 := CodesTo.comp (CodesTo.refl (Dt := Dt) (X := X) (ws := Cat.plusProgram ws)
                (flatten Cat ws (.tensor (.ident p) (.atom ((plusKinds Cat ws).cup Y)))) ([] ++ []))
              (CodesTo.comp (CodesTo.refl (flatten Cat ws (.tensor chi (.ident (dualStr (plusKinds Cat ws) Y)))) (kc ++ []))
                (CodesTo.tensor (CodesTo.refl (idL Cat ws Y) []) (CodesTo.tensor IH
                  (CodesTo.refl (idL Cat ws (dualStr (plusKinds Cat ws) Y)) []) cI) (plusVarCount_idL Cat ws _)) c1) c0
            have cwD : plusVarCount (whC Cat ws Y (dualStr (plusKinds Cat ws) Y)
                (flatten Cat ws (Disc.term (plusKinds Cat ws) dd))) = (whKeys kd).length := by
              rw [plusVarCount_whC, cD]; simp
            have s2 := CodesTo.comp (CodesTo.refl (Dt := Dt) (X := X) (ws := Cat.plusProgram ws)
                (flatten Cat ws (.tensor (.ident p) (.atom ((plusKinds Cat ws).cup Y)))) ([] ++ []))
              (CodesTo.comp (CodesTo.refl (flatten Cat ws (.tensor chi (.ident (dualStr (plusKinds Cat ws) Y)))) (kc ++ []))
                (codesTo_whC_comp Cat ws Y (dualStr (plusKinds Cat ws) Y) (kf := kd) (kg := cupKeys) cD
                  (plusVarCount_cupAtC Cat ws (Disc.front (plusKinds Cat ws) dd) (n - Y.length) Xw)) c1) c0
            have s3 := CodesTo.comp (CodesTo.refl (Dt := Dt) (X := X) (ws := Cat.plusProgram ws)
                (flatten Cat ws (.tensor (.ident p) (.atom ((plusKinds Cat ws).cup Y)))) ([] ++ []))
              (codesTo_comp_assoc' Cat ws (h := whC Cat ws Y (dualStr (plusKinds Cat ws) Y)
                (cupAtC Cat ws (Disc.front (plusKinds Cat ws) dd) (n - Y.length) Xw)) (kh := whKeys cupKeys) c1 cwD) c0
            have s4 := codesTo_comp_assoc' Cat ws (Dt := Dt) (X := X)
              (h := whC Cat ws Y (dualStr (plusKinds Cat ws) Y)
                (cupAtC Cat ws (Disc.front (plusKinds Cat ws) dd) (n - Y.length) Xw)) (kh := whKeys cupKeys) c0
              (by simp [plusVarCount, plusVarCount_whC, cD, hkc] :
                plusVarCount (.comp (flatten Cat ws (.tensor chi (.ident (dualStr (plusKinds Cat ws) Y))))
                  (whC Cat ws Y (dualStr (plusKinds Cat ws) Y) (flatten Cat ws (Disc.term (plusKinds Cat ws) dd)))) =
                  ((kc ++ []) ++ whKeys kd).length)
            have s5 := CodesTo.comp (CodesTo.refl (Dt := Dt) (X := X) (ws := Cat.plusProgram ws)
                (.comp (flatten Cat ws (.tensor (.ident p) (.atom ((plusKinds Cat ws).cup Y))))
                  (.comp (flatten Cat ws (.tensor chi (.ident (dualStr (plusKinds Cat ws) Y))))
                    (whC Cat ws Y (dualStr (plusKinds Cat ws) Y) (flatten Cat ws (Disc.term (plusKinds Cat ws) dd)))))
                (([] ++ []) ++ ((kc ++ []) ++ whKeys kd)))
              (codesTo_whC_cupAt Cat ws Xw Y (Disc.front (plusKinds Cat ws) dd) (dualStr (plusKinds Cat ws) Y) n hY
                (by omega) hLY hLd hLdY) (by simp [plusVarCount, plusVarCount_whC, cD, hkc])
            exact (s1.trans (s2.trans (s3.trans (s4.trans s5)))).of_keys (by simp) (by simp)
      | .bend Y, hv, hp, ht, hk =>
          unfold Disc.insertCup
          split_ifs with h0 h1
          · exact start h0
          · exact fin h1
          · have hn : n = Y.length := by
              rcases hp with h' | h' | h'
              · exact absurd h' h0
              · exact absurd h' h1
              · exact h'
            subst hn
            obtain ⟨hLY, hLdY⟩ := listed_of_cup_piece Cat ws ht
            have hk0 : k = [] := List.eq_nil_of_length_eq_zero (by rw [← hk]; simp [Disc.term])
            subst hk0
            exact (codesTo_cupBend Cat ws Xw Y hX hLY hLdY).of_keys rfl rfl
      | .pairing dd L Y R pp, hv, hp, ht, hk =>
          obtain ⟨vd, hf, -, hsrc, htgt⟩ := hv
          have htd := ht.comp_left
          have hLL : Cat.Listed L := ht.2 L (by simp [Disc.term, Term.idents])
          have hLR : Cat.Listed R := ht.2 R (by simp [Disc.term, Term.idents])
          have hLd := disc_listed Cat ws vd htd
          rw [hf] at hLd
          have hLY : Cat.Listed (Y ++ dualStr (plusKinds Cat ws) Y) := fun a ha => hLd a (by
            simp only [List.mem_append] at ha ⊢; tauto)
          have hE : WordsX Cat ws X pp.expr ((Y ++ dualStr (plusKinds Cat ws) Y).map X.letterOf) [] := by
            intro u v e ps he
            have h' := ((ht.comp_right.tensor_right.tensor_left).1 pp (by simp [Term.parts])).2.2 u v e ps he
            rw [show pp.src = Y ++ dualStr (plusKinds Cat ws) Y from hsrc, show pp.tgt = [] from htgt] at h'
            exact h'
          simp only [Disc.term, plusVarCount_flatten_comp, plusVarCount_flatten_tensor,
            plusVarCount_flatten_ident, zero_add, add_zero] at hk
          obtain ⟨kd, ke, rfl, hkd, hke⟩ := keys_split hk
          have cE : plusVarCount pp.expr = ke.length := hke.symm
          unfold Disc.insertCup
          split_ifs with h0 h1 h2
          · exact start h0
          · exact fin h1
          · have hpd : Disc.Placeable (plusKinds Cat ws) dd n := by
              rcases hp with h' | h' | h' | h'
              · exact absurd h' h0
              · exact absurd h' h1
              · exact h'.2
              · omega
            have IH := Disc.codesTo_insertCup hC Xw hX hX' dd n kd vd hpd htd hkd.symm
            rw [hf] at IH
            have cI : plusVarCount (flatten Cat ws ((dd.insertCup (plusKinds Cat ws) n Xw).term
                (plusKinds Cat ws))) = kd.length := by rw [Disc.plusVarCount_insertCup]; exact hkd.symm
            have s1 := CodesTo.comp IH (CodesTo.refl (flatten Cat ws (.tensor (.ident (L.take n ++
              (Xw ++ dualStr (plusKinds Cat ws) Xw) ++ L.drop n)) (.tensor (.atom pp) (.ident R)))) ([] ++ (ke ++ []))) cI
            have s2 := codesTo_comp_assoc Cat ws (Dt := Dt) (X := X) (f := flatten Cat ws (dd.term (plusKinds Cat ws)))
              (h := flatten Cat ws (.tensor (.ident (L.take n ++ (Xw ++ dualStr (plusKinds Cat ws) Xw) ++ L.drop n))
                (.tensor (.atom pp) (.ident R)))) (g := cupAtC Cat ws (L ++ Y ++ dualStr (plusKinds Cat ws) Y ++ R) n Xw) (kg := cupKeys)
              (kh := [] ++ (ke ++ [])) hkd.symm (plusVarCount_cupAtC Cat ws _ _ _)
            have s3 := CodesTo.comp (CodesTo.refl (Dt := Dt) (X := X) (ws := Cat.plusProgram ws)
              (flatten Cat ws (dd.term (plusKinds Cat ws))) kd)
              (codesTo_cupPairL Cat ws (Dt := Dt) (X := X) Xw L Y R n h2 hLL hLY hLR hX hX' hE cE) hkd.symm
            have s4 := codesTo_comp_assoc' Cat ws (Dt := Dt) (X := X) (f := flatten Cat ws (dd.term (plusKinds Cat ws)))
              (h := cupAtC Cat ws (L ++ R) n Xw) (kh := cupKeys) hkd.symm
              (by simp [hke] : plusVarCount (flatten Cat ws (.tensor (.ident L) (.tensor (.atom pp) (.ident R)))) =
                ([] ++ (ke ++ []) : List PlusVarKey).length)
            exact (s1.trans (s2.trans (s3.trans s4))).of_keys (by simp) (by simp)
          · have hpd : Disc.Placeable (plusKinds Cat ws) dd (n + 2 * Y.length) := by
              rcases hp with h' | h' | h' | h'
              · exact absurd h' h0
              · exact absurd h' h1
              · omega
              · exact h'.2
            have IH := Disc.codesTo_insertCup hC Xw hX hX' dd (n + 2 * Y.length) kd vd hpd htd hkd.symm
            rw [hf] at IH
            have cI : plusVarCount (flatten Cat ws ((dd.insertCup (plusKinds Cat ws) (n + 2 * Y.length) Xw).term
                (plusKinds Cat ws))) = kd.length := by rw [Disc.plusVarCount_insertCup]; exact hkd.symm
            have s1 := CodesTo.comp IH (CodesTo.refl (flatten Cat ws (.tensor (.ident L) (.tensor (.atom pp)
              (.ident (R.take (n - L.length) ++ (Xw ++ dualStr (plusKinds Cat ws) Xw) ++ R.drop (n - L.length))))))
              ([] ++ (ke ++ []))) cI
            have s2 := codesTo_comp_assoc Cat ws (Dt := Dt) (X := X) (f := flatten Cat ws (dd.term (plusKinds Cat ws)))
              (h := flatten Cat ws (.tensor (.ident L) (.tensor (.atom pp)
                (.ident (R.take (n - L.length) ++ (Xw ++ dualStr (plusKinds Cat ws) Xw) ++ R.drop (n - L.length))))))
              (g := cupAtC Cat ws (L ++ Y ++ dualStr (plusKinds Cat ws) Y ++ R) (n + 2 * Y.length) Xw) (kg := cupKeys)
              (kh := [] ++ (ke ++ [])) hkd.symm (plusVarCount_cupAtC Cat ws _ _ _)
            have s3 := CodesTo.comp (CodesTo.refl (Dt := Dt) (X := X) (ws := Cat.plusProgram ws)
              (flatten Cat ws (dd.term (plusKinds Cat ws))) kd)
              (codesTo_cupPairR Cat ws (Dt := Dt) (X := X) hC Xw L Y R n (by omega) hLL hLY hLR hX hX' hE cE) hkd.symm
            have s4 := codesTo_comp_assoc' Cat ws (Dt := Dt) (X := X) (f := flatten Cat ws (dd.term (plusKinds Cat ws)))
              (h := cupAtC Cat ws (L ++ R) n Xw) (kh := cupKeys) hkd.symm
              (by simp [hke] : plusVarCount (flatten Cat ws (.tensor (.ident L) (.tensor (.atom pp) (.ident R)))) =
                ([] ++ (ke ++ []) : List PlusVarKey).length)
            exact (s1.trans (s2.trans (s3.trans s4))).of_keys (by simp) (by simp)
      | .bendFront q dd Y, hv, hp, ht, hk =>
          unfold Disc.insertCup
          split_ifs with h0 h1
          · exact start h0
          · exact fin h1
          · obtain ⟨hn, hpd⟩ : n ≤ (Disc.front (plusKinds Cat ws) dd).length ∧ Disc.Placeable (plusKinds Cat ws) dd n := by
              rcases hp with h' | h' | h'
              · exact absurd h' h0
              · exact absurd h' h1
              · exact h'
            have htd := ht.comp_right.tensor_left
            have hLdY : Cat.Listed (dualStr (plusKinds Cat ws) Y) := ht.2 _ (by simp [Disc.term, Term.idents])
            simp only [Disc.term, plusVarCount_flatten_comp, plusVarCount_flatten_tensor, plusVarCount_flatten_cup,
              plusVarCount_flatten_ident, zero_add, add_zero] at hk
            have IH := Disc.codesTo_insertCup hC Xw hX hX' dd n k hv.1 hpd htd hk
            have cI : plusVarCount (flatten Cat ws ((dd.insertCup (plusKinds Cat ws) n Xw).term
                (plusKinds Cat ws))) = k.length := by rw [Disc.plusVarCount_insertCup]; exact hk
            have c0 : plusVarCount (flatten Cat ws (.tensor (.ident q) (.atom ((plusKinds Cat ws).cup Y)))) =
                ([] ++ [] : List PlusVarKey).length := by simp
            have s1 := CodesTo.comp (CodesTo.refl (Dt := Dt) (X := X) (ws := Cat.plusProgram ws)
                (flatten Cat ws (.tensor (.ident q) (.atom ((plusKinds Cat ws).cup Y)))) ([] ++ []))
              (CodesTo.tensor IH (CodesTo.refl (idL Cat ws (dualStr (plusKinds Cat ws) Y)) []) cI) c0
            have s2 := CodesTo.comp (CodesTo.refl (Dt := Dt) (X := X) (ws := Cat.plusProgram ws)
                (flatten Cat ws (.tensor (.ident q) (.atom ((plusKinds Cat ws).cup Y)))) ([] ++ []))
              (codesTo_cupTensorLeft Cat ws (Dt := Dt) (X := X) (kr := []) Xw (Disc.front (plusKinds Cat ws) dd)
                (dualStr (plusKinds Cat ws) Y) n hn (disc_listed Cat ws hv.1 htd) hLdY (disc_out Cat ws hv.1 htd)
                (ident_out Cat ws hLdY) hk) c0
            have s3 := codesTo_comp_assoc' Cat ws (Dt := Dt) (X := X)
              (h := cupAtC Cat ws (Disc.front (plusKinds Cat ws) dd ++ dualStr (plusKinds Cat ws) Y) n Xw)
              (kh := cupKeys) c0 (by simp [plusVarCount, hk, plusVarCount_idL] :
                plusVarCount (.tensor (flatten Cat ws (dd.term (plusKinds Cat ws)))
                  (idL Cat ws (dualStr (plusKinds Cat ws) Y))) = (k ++ [] : List PlusVarKey).length)
            exact (s1.trans (s2.trans s3)).of_keys (by simp) (by simp)

/-- **The construction (C1) with a cup pushed into it codes into the construction followed by the cup placed in its
front.** -/
theorem Body.codesTo_insertCup (hC : CupFacts Dt X (Cat.plusProgram ws)) (Xw : Word) (hX : Cat.Listed Xw)
    (hX' : Cat.Listed (dualStr (plusKinds Cat ws) Xw)) :
    ∀ (b : Body Letter (Section14Composite.Piece P)) (n : ℕ) (k : List PlusVarKey), b.Valid (plusKinds Cat ws) →
      b.Placeable (plusKinds Cat ws) n → PiecesTyped Cat ws X (b.term (plusKinds Cat ws)) →
      plusVarCount (flatten Cat ws (b.term (plusKinds Cat ws))) = k.length →
      CodesTo Dt X (Cat.plusProgram ws) (flatten Cat ws ((b.insertCup (plusKinds Cat ws) n Xw).term (plusKinds Cat ws))) k
        (.comp (flatten Cat ws (b.term (plusKinds Cat ws))) (cupAtC Cat ws (b.front (plusKinds Cat ws)) n Xw))
        (k ++ cupKeys)
  | .nil, n, k, _, _, _, hk => by
      have hk0 : k = [] := List.eq_nil_of_length_eq_zero (by rw [← hk]; simp [Body.term])
      subst hk0
      exact (codesTo_cupNil Cat ws Xw n).of_keys rfl rfl
  | .disc dd r, n, k, hv, hp, ht, hk => by
      simp only [Body.term, plusVarCount_flatten_tensor] at hk
      obtain ⟨kd, kr, rfl, hkd, hkr⟩ := keys_split hk
      unfold Body.insertCup
      split_ifs with h1
      · have hpd : Disc.Placeable (plusKinds Cat ws) dd n := by
          rcases hp with h' | h'
          · exact h'.2
          · omega
        have IH := Disc.codesTo_insertCup hC Xw hX hX' dd n kd hv.1 hpd ht.tensor_left hkd.symm
        have cI : plusVarCount (flatten Cat ws ((dd.insertCup (plusKinds Cat ws) n Xw).term
            (plusKinds Cat ws))) = kd.length := by rw [Disc.plusVarCount_insertCup]; exact hkd.symm
        have s1 := CodesTo.tensor IH (CodesTo.refl (flatten Cat ws (r.term (plusKinds Cat ws))) kr) cI
        have s2 := codesTo_cupTensorLeft Cat ws (Dt := Dt) (X := X) (kr := kr) Xw (Disc.front (plusKinds Cat ws) dd)
          (Body.front (plusKinds Cat ws) r) n h1 (disc_listed Cat ws hv.1 ht.tensor_left)
          (body_listed Cat ws hv.2 ht.tensor_right) (disc_out Cat ws hv.1 ht.tensor_left)
          (body_out Cat ws hv.2 ht.tensor_right) hkd.symm
        exact (s1.trans s2).of_keys rfl rfl
      · have hpr : Body.Placeable (plusKinds Cat ws) r (n - (Disc.front (plusKinds Cat ws) dd).length) := by
          rcases hp with h' | h'
          · omega
          · exact h'.2
        have IH := Body.codesTo_insertCup hC Xw hX hX' r _ kr hv.2 hpr ht.tensor_right hkr.symm
        have s1 := CodesTo.tensor (CodesTo.refl (flatten Cat ws (dd.term (plusKinds Cat ws))) kd) IH hkd.symm
        have s2 := codesTo_cupTensorRight Cat ws (Dt := Dt) (X := X) hC Xw (Disc.front (plusKinds Cat ws) dd)
          (Body.front (plusKinds Cat ws) r) n (by omega) (disc_listed Cat ws hv.1 ht.tensor_left)
          (body_listed Cat ws hv.2 ht.tensor_right) (disc_out Cat ws hv.1 ht.tensor_left)
          (body_out Cat ws hv.2 ht.tensor_right) hkd.symm hkr.symm
        exact (s1.trans s2).of_keys rfl rfl
  | .leg w r, n, k, hv, hp, ht, hk => by
      have hw : Cat.Listed w := ht.2 w (by simp [Body.term, Term.idents])
      simp only [Body.term, plusVarCount_flatten_tensor, plusVarCount_flatten_ident, zero_add] at hk
      unfold Body.insertCup
      split_ifs with h1
      · have hn : n ≤ w.length := by rcases h1 with h' | h' <;> omega
        exact (codesTo_cupLegs Cat ws (Dt := Dt) (X := X) (kr := k) Xw w (Body.front (plusKinds Cat ws) r) n hn hw
          (body_listed Cat ws hv ht.tensor_right) (body_out Cat ws hv ht.tensor_right)).of_keys (by simp) (by simp)
      · have hpr : Body.Placeable (plusKinds Cat ws) r (n - w.length) := by
          rcases hp with h' | h' | h'
          · exact absurd (.inl h') h1
          · exact absurd (.inr h') h1
          · exact h'.2
        have hnw : w.length ≤ n := by
          by_contra hc; exact h1 (.inl (by omega))
        have IH := Body.codesTo_insertCup hC Xw hX hX' r _ k hv hpr ht.tensor_right hk
        have s1 := CodesTo.tensor (CodesTo.refl (idL Cat ws w) []) IH (plusVarCount_idL Cat ws w)
        have s2 := codesTo_cupTensorRight Cat ws (Dt := Dt) (X := X) (kd := []) hC Xw w
          (Body.front (plusKinds Cat ws) r) n hnw hw (body_listed Cat ws hv ht.tensor_right) (ident_out Cat ws hw)
          (body_out Cat ws hv ht.tensor_right) (plusVarCount_idL Cat ws w) hk
        exact (s1.trans s2).of_keys (by simp) (by simp)
end

end SymPlGH.Paper.Section14Record
