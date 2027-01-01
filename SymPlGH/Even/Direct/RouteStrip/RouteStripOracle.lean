module

public import SymPlGH.Even.Direct.MidSegKeys
public import SymPlGH.Even.Direct.PathTermLists
public import SymPlGH.Even.Direct.Typed.TypedSelLifts
public import SymPlGH.Even.Direct.TD.TDWalkPairs
public import SymPlGH.Even.Direct.Typed.TypedReadFold

/-!
# The oracle value of a strip of the route split at its letter midpoint

See Lemma 14.37 (the strip reads the far word and the reversed dual word),
Lemma 14.37, at the lifts of the letters (Lemmas 13.25 and 14.37).

A term along one path (`PathTerm`: references and empty explicit words) is read the same way at every grouping of its
references: typed at the lifts of its letters, its selected word is that of its references in order, each read at the
lift of its first letter (`den_typedSelL_pathTerm`). The split of a strip value at its letter midpoint (`stripNorm`)
regroups the references, so it keeps the selected word (`den_typedSelL_split`); the first part carries the letters of
the references within the midpoint (`length_den_typedSelL_catAll`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Terms along one path -/

section Refs

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- A term along one path has no repeated reference. -/
theorem noDupRef_of_pathTerm {G : Type} : ∀ σ : DecoSel R G, PathTerm σ → NoDupRef σ
  | .lit _, _ => trivial
  | .ref _ _ _, _ => trivial
  | .cat x y, h => ⟨noDupRef_of_pathTerm x h.1, noDupRef_of_pathTerm y h.2⟩
  | .dupRef _ _ _ _, h => h.elim

/-- A concatenation of references is a term along one path. -/
theorem pathTerm_catAll_refs {G : Type} (rs : List (ℕ × G × Bool)) :
    PathTerm (DecoSel.catAll (R := R) (rs.map fun r => .ref r.1 r.2.1 r.2.2)) :=
  CutGraph.pathTerm_catAll _ fun x hx => by
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
    trivial

end Refs

/-! ## The selected words of values made of references -/

section Den

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)
  (PT : DecoProgram) (DT : DecoReading RT)

/-- The number of letters of a list of references. -/
def refsWordLen (rs : List (ℕ × RT.Perms × Bool)) : ℕ := (rs.map fun r => (decoWordAt P r.1 r.2.2).length).sum

/-- **The selected word of a list of references**, each typed at the lift of its first letter. -/
def refsDen : List (ℕ × RT.Perms × Bool) → List H → SelWord RT
  | [], _ => []
  | r :: rs, ls => DecoSel.den PT DT (typedSelL T lo hreaders P (.ref r.1 r.2.1 r.2.2) ls) ++
      refsDen rs (ls.drop (decoWordAt P r.1 r.2.2).length)

/-- The denotation of concatenated references splits into the two parts. -/
theorem refsDen_append : ∀ (rs₁ rs₂ : List (ℕ × RT.Perms × Bool)) (ls : List H),
    refsDen T lo hreaders P PT DT (rs₁ ++ rs₂) ls =
      refsDen T lo hreaders P PT DT rs₁ ls ++ refsDen T lo hreaders P PT DT rs₂ (ls.drop (refsWordLen P rs₁))
  | [], _, ls => by simp [refsDen, refsWordLen]
  | r :: rs₁, rs₂, ls => by
      simp only [List.cons_append, refsDen, refsDen_append rs₁ rs₂, List.append_assoc, List.drop_drop, refsWordLen,
        List.map_cons, List.sum_cons]

/-- The letters of a value made of references are those of its references. -/
theorem length_decoSelLetters_pathTerm :
    ∀ σ : DecoSel R₀ RT.Perms, PathTerm σ → (decoSelLetters lo P σ).length = refsWordLen P σ.refs
  | .lit s, h => by
      subst h
      rfl
  | .ref j g b, _ => by simp [decoSelLetters, DecoSel.refs, refsWordLen]
  | .cat x y, h => by
      simp only [decoSelLetters, DecoSel.refs, List.length_append, length_decoSelLetters_pathTerm x h.1,
        length_decoSelLetters_pathTerm y h.2, refsWordLen, List.map_append, List.sum_append]
  | .dupRef _ _ _ _, h => h.elim

/-- **A value made of references typed at the lifts of its letters reads its references in order**, each at the lift
of its first letter. -/
theorem den_typedSelL_pathTerm :
    ∀ (σ : DecoSel R₀ RT.Perms) (ls : List H), PathTerm σ →
      DecoSel.den PT DT (typedSelL T lo hreaders P σ ls) = refsDen T lo hreaders P PT DT σ.refs ls
  | .lit s, ls, h => by
      subst h
      simp [typedSelL, DecoSel.den, DecoSel.refs, refsDen, LiftedLetters.selWordL]
  | .ref j g b, ls, _ => by simp [DecoSel.refs, refsDen]
  | .cat x y, ls, h => by
      simp only [typedSelL, DecoSel.den, DecoSel.refs, refsDen_append, den_typedSelL_pathTerm x ls h.1,
        den_typedSelL_pathTerm y _ h.2, length_decoSelLetters_pathTerm lo P x h.1]
  | .dupRef _ _ _ _, _, h => h.elim

/-- **A value made of references regrouped at any reference reads the same selected word**: the concatenation of
its first `k` references, then of the others (the split of a strip value at its letter midpoint, `stripNorm`). -/
theorem den_typedSelL_split (σ : DecoSel R₀ RT.Perms) (hσ : PathTerm σ) (k : ℕ) (ls : List H) :
    DecoSel.den PT DT (typedSelL T lo hreaders P
        (.cat (DecoSel.catAll ((σ.refs.take k).map fun r => .ref r.1 r.2.1 r.2.2))
          (DecoSel.catAll ((σ.refs.drop k).map fun r => .ref r.1 r.2.1 r.2.2))) ls) =
      DecoSel.den PT DT (typedSelL T lo hreaders P σ ls) := by
  simp only [typedSelL, DecoSel.den]
  rw [den_typedSelL_pathTerm T lo hreaders P PT DT _ ls (pathTerm_catAll_refs _),
    den_typedSelL_pathTerm T lo hreaders P PT DT _ _ (pathTerm_catAll_refs _),
    length_decoSelLetters_pathTerm lo P _ (pathTerm_catAll_refs _), DecoSel.refs_catAll_ref,
    DecoSel.refs_catAll_ref, ← refsDen_append, List.take_append_drop,
    den_typedSelL_pathTerm T lo hreaders P PT DT σ ls hσ]

/-- **The selected word of a list of references has the letters of the references.** -/
theorem length_refsDen (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (tl : Letter → H → Letter)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (D : DecoReading RT) :
    ∀ (rs : List (ℕ × RT.Perms × Bool)) (ls : List H),
      (refsDen T lo hreaders P (typedDecoProgram T lo tl P) D rs ls).length = refsWordLen P rs
  | [], _ => rfl
  | r :: rs, ls => by
      have h1 : (DecoSel.den (typedDecoProgram T lo tl P) D
          (typedSelL T lo hreaders P (.ref r.1 r.2.1 r.2.2) ls)).length = (decoWordAt P r.1 r.2.2).length := by
        rw [← DecoSel.len_eq]
        exact len_typedDecoPort lo tl P hdual hmate r.1 r.2.2 _
      simp only [refsDen, List.length_append, h1, length_refsDen hmate tl hdual D rs, refsWordLen, List.map_cons,
        List.sum_cons]

/-- **The first part of a regrouped value has the letters of its references.** -/
theorem length_den_typedSelL_catAll (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (tl : Letter → H → Letter) (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (D : DecoReading RT) (rs : List (ℕ × RT.Perms × Bool)) (ls : List H) :
    (DecoSel.den (typedDecoProgram T lo tl P) D
        (typedSelL T lo hreaders P (DecoSel.catAll (rs.map fun r => .ref r.1 r.2.1 r.2.2)) ls)).length =
      refsWordLen P rs := by
  rw [den_typedSelL_pathTerm T lo hreaders P _ D _ ls (pathTerm_catAll_refs _), DecoSel.refs_catAll_ref]
  exact length_refsDen T lo hreaders P hmate tl hdual D rs ls

/-- **A value made of references split at a reference, its members read, is a concatenation typed at the lifts**
whose selected word is that of the value and whose first part has the letters of the first `k` references
(Lemma 14.37: the oracle value of a strip split at its letter midpoint). -/
theorem typedSelL_split_map (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (tl : Letter → H → Letter)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (D : DecoReading RT)
    (σ : DecoSel R₀ ℕ) (hσ : PathTerm σ) (k : ℕ) (val : ℕ → RT.Perms) (ls : List H) :
    ∃ x z, typedSelL T lo hreaders P
        ((DecoSel.cat (DecoSel.catAll ((σ.refs.take k).map fun r => .ref r.1 r.2.1 r.2.2))
          (DecoSel.catAll ((σ.refs.drop k).map fun r => .ref r.1 r.2.1 r.2.2))).map val) ls = .cat x z ∧
      DecoSel.den (typedDecoProgram T lo tl P) D (.cat x z) =
        DecoSel.den (typedDecoProgram T lo tl P) D (typedSelL T lo hreaders P (σ.map val) ls) ∧
      (DecoSel.den (typedDecoProgram T lo tl P) D x).length =
        ((σ.refs.take k).map fun r => (decoWordAt P r.1 r.2.2).length).sum := by
  have hm : ∀ rs : List (ℕ × ℕ × Bool),
      (DecoSel.catAll (R := R₀) (rs.map fun r => .ref r.1 r.2.1 r.2.2)).map val =
        DecoSel.catAll ((rs.map fun r => (r.1, val r.2.1, r.2.2)).map fun r => .ref r.1 r.2.1 r.2.2) := by
    intro rs
    rw [DecoSel.map_catAll, List.map_map, List.map_map]
    rfl
  refine ⟨_, _, rfl, ?_, ?_⟩
  · have h := den_typedSelL_split T lo hreaders P (typedDecoProgram T lo tl P) D (σ.map val)
      (CutGraph.pathTerm_map val σ hσ) k ls
    simp only [hm, refs_map_members, ← List.map_take, ← List.map_drop, List.map_map] at h ⊢
    exact h
  · simp only [hm]
    rw [length_den_typedSelL_catAll T lo hreaders P hmate tl hdual D, refsWordLen, List.map_map]
    rfl

/-- **A term typed from a left lift reads the typed word of its letters** (Lemma 13.25), its references without
letters at the lift `1`. -/
theorem letters_den_typedSelZ (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (tl : Letter → H → Letter)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (D : DecoReading RT)
    (hlo : ∀ x l, D.lo (tl x l) = T.lo l (lo x)) :
    ∀ (σ : DecoSel R₀ RT.Perms) (l : H), NoDupRef σ →
      SelWord.letters (DecoSel.den (typedDecoProgram T lo tl P) D (typedSelZ T lo hreaders P σ l)) =
        T.word (decoSelLetters lo P σ) l
  | .lit s, l, _ => LiftedLetters.letters_selWord T R₀.readerCount hreaders s l rfl
  | .ref j g b, l, _ => by
      simp only [typedSelZ, decoSelLetters]
      rw [letters_den_ref_typed hmate hdual P D hlo]
      unfold refLiftZ
      split_ifs with h
      · have h' : ((decoWordAt P j b).map Prod.fst).map lo = [] := by
          rw [← List.length_eq_zero_iff, List.length_map, List.length_map, h]
        rw [h']
        rfl
      · rfl
  | .cat x y, l, h => by
      have hx := letters_den_typedSelZ hmate tl hdual D hlo x l h.1
      have hy := letters_den_typedSelZ hmate tl hdual D hlo y (wordPerm T.σ (decoSelLetters lo P x) * l) h.2
      simp only [typedSelZ, DecoSel.den_cat, decoSelLetters, LiftedLetters.word_append, ← hx, ← hy]
      simp only [SelWord.letters, List.map_append]
  | .dupRef _ _ _ _, _, h => h.elim

/-- **The oracle value of a strip read at running lifts carries the far word and the reversed dual word**
(Lemma 14.37): a value whose letters are a word `W` of good letters followed by its
reversed dual word, read at the lifts running from `ρ` along its letters, reads the typed word of `W` at `ρ`, its own
far word, followed by the reversed word of the duals of its typed letters. -/
theorem letters_den_typedSelL_strip {leg : List (Fin R₀.letters) → Prop} {good : Fin R₀.letters → Prop}
    {lineT : Fin RT.letters → Bool} (ℓ₀T : Fin RT.letters) {far dualL : Fin R₀.letters → Fin R₀.letters}
    {nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)}
    {gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
      OExpr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    (laws : TypedGateLaws T leg good lineT far dualL nextPort gate)
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (tl : Letter → H → Letter)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (D : DecoReading RT)
    (hlo : ∀ x l, D.lo (tl x l) = T.lo l (lo x)) (σ : DecoSel R₀ RT.Perms) (hnd : NoDupRef σ) (ls : List H)
    (ρ : H) (W : List (Fin R₀.letters)) (hW : ∀ a ∈ W, good a)
    (hLu : decoSelLetters lo P σ = W ++ (W.map dualL).reverse)
    (hls : ls.take (decoSelLetters lo P σ).length = runLifts ρ ((decoSelLetters lo P σ).map T.σ)) :
    SelWord.letters (DecoSel.den (typedDecoProgram T lo tl P) D (typedSelL T lo hreaders P σ ls)) =
      (T.word W ρ).map (farOf lineT ℓ₀T) ++ ((T.word W ρ).map (dualOf RT lineT ℓ₀T)).reverse := by
  rw [typedSelL_eq_typedSelZ T lo hreaders P σ ls ρ hls, letters_den_typedSelZ T lo hreaders P hmate tl hdual D hlo σ ρ
    hnd, hLu, LiftedLetters.word_append, laws.word_dualRev W hW ρ, laws.map_farOf_word W hW ρ]

/-- **The oracle value of a strip split at its letter midpoint** (Lemma 14.37;
the hypothesis `hOrS` of `routeStrips_keep` at one strip): a value made of references whose letters are a word `W` of
good letters followed by its reversed dual word, split after references carrying `|W|` letters, its members read and
typed at the lifts running from `ρ`, is a concatenation `x z` reading the typed far word of `W` at `ρ` followed by the
reversed duals, its first part `x` of `|W|` letters. -/
theorem stripOracle_at {leg : List (Fin R₀.letters) → Prop} {good : Fin R₀.letters → Prop}
    {lineT : Fin RT.letters → Bool} (ℓ₀T : Fin RT.letters) {far dualL : Fin R₀.letters → Fin R₀.letters}
    {nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)}
    {gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
      OExpr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    (laws : TypedGateLaws T leg good lineT far dualL nextPort gate)
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (tl : Letter → H → Letter)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (D : DecoReading RT)
    (hlo : ∀ x l, D.lo (tl x l) = T.lo l (lo x)) (σ : DecoSel R₀ ℕ) (hσ : PathTerm σ) (k : ℕ)
    (val : ℕ → RT.Perms) (ls : List H) (ρ : H) (W : List (Fin R₀.letters)) (hW : ∀ a ∈ W, good a)
    (hk : ((σ.refs.take k).map fun r => (decoWordAt P r.1 r.2.2).length).sum = W.length)
    (hLu : decoSelLetters lo P σ = W ++ (W.map dualL).reverse)
    (hls : ls.take (decoSelLetters lo P σ).length = runLifts ρ ((decoSelLetters lo P σ).map T.σ)) :
    ∃ x z, typedSelL T lo hreaders P
        ((DecoSel.cat (DecoSel.catAll ((σ.refs.take k).map fun r => .ref r.1 r.2.1 r.2.2))
          (DecoSel.catAll ((σ.refs.drop k).map fun r => .ref r.1 r.2.1 r.2.2))).map val) ls = .cat x z ∧
      SelWord.letters (DecoSel.den (typedDecoProgram T lo tl P) D (.cat x z)) =
        (T.word W ρ).map (farOf lineT ℓ₀T) ++ ((T.word W ρ).map (dualOf RT lineT ℓ₀T)).reverse ∧
      DecoSel.len (typedDecoProgram T lo tl P) x = W.length := by
  obtain ⟨x, z, hxz, hden, hlen⟩ := typedSelL_split_map T lo hreaders P hmate tl hdual D σ hσ k val ls
  refine ⟨x, z, hxz, ?_, ?_⟩
  · rw [hden]
    have hL : decoSelLetters lo P (σ.map val) = decoSelLetters lo P σ := decoSelLetters_map P val σ
    exact letters_den_typedSelL_strip T lo hreaders P ℓ₀T laws hmate tl hdual D hlo (σ.map val)
      (noDupRef_of_pathTerm _ (CutGraph.pathTerm_map val σ hσ)) ls ρ W hW (hL.trans hLu) (by rw [hL]; exact hls)
  · rw [DecoSel.len_eq _ D, hlen, hk]

end Den

end SymPlGH.Record.Direct
