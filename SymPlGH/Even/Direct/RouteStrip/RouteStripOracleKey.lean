module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripWordMapAt
public import SymPlGH.Even.Direct.Route.RouteNormP
public import SymPlGH.Even.Direct.Route.RouteEnvTables
public import SymPlGH.Even.Direct.RouteStrip.RouteStripChildLift
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportSegment
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportClosed
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandForm

/-!
# The strip values of the oracle of the route at the visits of the walk

See Lemmas 14.36 and 14.37, at the lifts of the letters
(Lemma 14.37).

At every island strip of the expression of an entry of the route the merged table reads one node `n` forward and then
as its dual under the address `0` of the unit (`routeStripKey_fit_zero`). The table split by the kinds of the word
nodes splits this value after its first reading (`stripNorm_pair`), the unit word reads `1`
(`pairValue_left_zero`), and the lifts of the turn coordinates run from the right lift along the letters of the value,
whose permutation is trivial (`wordPerm_stripPair`, `routeStrips_pre`). So the typed oracle at the strip is a run of
the typed copy of `n` and then the reference under the unit to the typed copy of `n` at the right lift of the strip
(`tdOracleL_normTurns_strip`, `wordNodesFit_stripKeyOracle`). A condition at
every word node at its right lift holds at the right lift of every visit of the walk (`wordNodesFit_rowVisits`,
`wordNodesFit_coreReached`): the right lift of a strip visit is the right lift of its strip node. When the source of a
word subdivision is between its outer words of equal lengths and its ports are the enlarged leg and the far word `F`
around it, its outer words are `F` and `Fᵛ` (`stripOuter_of_ports`); when the letters of the value read the letters of
`F` and its dual, the node `n` reads `F` forward and its port word in the orientation `true` has the letters of `Fᵛ`
(`keyWords_of_letters`). Along the walk of an island core whose root has the outer words of its word subdivisions
(`ProbeWords`), every reached node has them (`probeWords_walkVisits`, `probeWords_coreReached`), so every reached word
subdivision has its source between its outer words (`stripWords_coreReached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The split of a strip value of one node -/

section Split

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type}

/-- **A value reading one nonempty node forward and then as its dual splits after the first reading**, each reading
followed by the empty word. -/
theorem stripNorm_pair (len : ℕ → ℕ) (n : ℕ) (x : G) (hn : len n ≠ 0) :
    stripNorm len (DecoSel.cat (R := R) (.ref n x true) (.ref n x false)) =
      .cat (.cat (.ref n x true) (.lit [])) (.cat (.ref n x false) (.lit [])) := by
  have hm : midRefs len (DecoSel.cat (R := R) (.ref n x true) (.ref n x false)) = 1 :=
    midRefs_of_halves (xs := [(n, x, true)]) (ys := [(n, x, false)]) rfl (by simp)
      (by simp only [List.mem_singleton, forall_eq]; omega)
  have hne : (DecoSel.cat (R := R) (.ref n x true) (.ref n x false)).refs ≠ [] := by simp [DecoSel.refs]
  unfold stripNorm
  simp only [hne, ↓reduceIte]
  rw [hm]
  rfl

end Split

/-! ## The strip values of the typed oracle over the split table -/

section Oracle

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

omit [Fintype H] in
/-- **The letters of one node read forward and then as its dual have the trivial permutation.** -/
theorem wordPerm_stripPair (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) {G : Type} (n : ℕ) (x : G) :
    wordPerm T.σ (decoSelLetters lo P (DecoSel.cat (R := R₀) (.ref n x true) (.ref n x false))) = 1 := by
  simp only [decoSelLetters, wordPerm_append]
  rw [wordPerm_decoWordAt_false (T := T) (lo := lo) (P := P) hmate n]
  simp [decoWordAt]

/-- **The strip value of the typed oracle over the table split by the kinds of the word nodes** (Lemma 14.37): when the
listed value at a key of kind `3` reads a nonempty node `n` forward and then as its dual under the address `0`, the
members are read by `val` with `val 0 = 1`, and the lifts at the key run from `ρ` along the letters of the value, the
typed value is a run of the typed copy of `n` and then the reference under the unit to the typed copy of `n` at
`stripLift … false ρ = ρ`, each followed by the empty word. -/
theorem tdOracleL_normTurns_strip (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (Tm : List (ℕ × DecoSel R₀ ℕ)) (kinds : List ℕ) (val : ℕ → RT.Perms) (hval : val 0 = 1)
    (lifts : List (List H)) (off n : ℕ)
    (hlk : (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false))
    (hk : kinds.getD off 0 = 3) (hn : P.len n ≠ 0) (ρ : H)
    (hrun : (lifts.getD off []).take (decoSelLetters lo P ((Tm.lookup off).getD (.lit []))).length =
      runLifts ρ ((decoSelLetters lo P ((Tm.lookup off).getD (.lit []))).map T.σ)) :
    ∃ (l₁ : H) (g₁ : RT.Perms), tdOracleL T lo hreaders₀ P (tableOracle (normTurns P.len kinds Tm) val) lifts off =
      .cat (.cat (.ref (typedAddr n l₁) g₁ true) (.lit []))
        (.cat (.ref (typedAddr n (stripLift T lo P n false ρ)) 1 false) (.lit [])) := by
  have hsome : Tm.lookup off = some (.cat (.ref n 0 true) (.ref n 0 false)) := by
    cases h : Tm.lookup off with
    | none => rw [h] at hlk; simp at hlk
    | some σ => rw [h] at hlk; exact congrArg some hlk
  have hlk' : (normTurns P.len kinds Tm).lookup off =
      some (.cat (.cat (.ref n 0 true) (.lit [])) (.cat (.ref n 0 false) (.lit []))) := by
    rw [lookup_normTurns, hsome, hk, Option.map_some, normAt_strip, stripNorm_pair P.len n 0 hn]
  rw [hlk] at hrun
  refine tdOracleL_tableOracle_strip T lo hreaders₀ P hmate (normTurns P.len kinds Tm) val hval lifts off n true false
    hlk' ρ 1 ?_ ?_ hn
  · have h1 := wordPerm_stripPair T lo P hmate n (0 : ℕ)
    simpa [decoSelLetters] using h1
  · simpa [decoSelLetters] using hrun

/-- **At every strip table the typed oracle over the split table reads the key of its node at its right lift**
(Lemma 14.37): at every strip table `l : a → b` of the expression, other than
the transports, when the listed value reads one node `n` forward and then as its dual under the address `0` (`hkey`),
the lifts of its turn coordinates run from the right lift along its letters (`hpre`) and `val 0 = 1`, the typed oracle
there on a nonempty `n` is a run of the typed copy of `n` and then the reference under the unit to the typed copy of
`n` at the right lift of the table. -/
theorem wordNodesFit_stripKeyOracle (X : CompressedExpansion R₀.signature) (stripL : ℕ → Bool) (trLabel : ℕ)
    (htr : ∀ l, stripL l = true → l ≠ trLabel)
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹) (ws : WordProgram)
    (wp : CExpr R₀.signature → List ℕ) (Tm : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → RT.Perms) (hval : val 0 = 1)
    (c : CExpr R₀.signature)
    (hkey : WordNodesFit T X ws (fun _ J off => ∀ l a b, J = .table l a b → stripL l = true →
      ∃ n, (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false)) 1 c 0)
    (hpre : WordNodesFit T X ws (fun ρ J off => ∀ l a b, J = .table l a b → stripL l = true →
      ((slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c).getD off []).take
          (decoSelLetters X.letterOf P ((Tm.lookup off).getD (.lit []))).length =
        runLifts ρ ((decoSelLetters X.letterOf P ((Tm.lookup off).getD (.lit []))).map T.σ) ∧
      (decoSelLetters X.letterOf P ((Tm.lookup off).getD (.lit []))).length + (portWordAt ws a).length =
        (portWordAt ws b).length) 1 c 0) :
    WordNodesFit T X ws (fun ρ J off => ∀ l a b, J = .table l a b → stripL l = true → ∃ n,
      (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧ (P.len n ≠ 0 →
        ∃ (l₁ : H) (g₁ : RT.Perms), tdOracleL T X.letterOf hreaders₀ P
          (tableOracle (normTurns P.len (wordKinds stripL trLabel c) Tm) val)
          (slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c) off =
            .cat (.cat (.ref (typedAddr n l₁) g₁ true) (.lit []))
              (.cat (.ref (typedAddr n (stripLift T X.letterOf P n false ρ)) 1 false) (.lit [])))) 1 c 0 := by
  refine WordNodesFit.mono (fun ρ J off h => ?_) 1 c 0
    (WordNodesFit.and 1 c 0 (WordNodesFit.and 1 c 0 hkey hpre) (wordNodesFit_kinds_self stripL trLabel T X ws 1 c))
  obtain ⟨⟨hkey', hpre'⟩, hk⟩ := h
  intro l a b hJ hsl
  subst hJ
  obtain ⟨n, hn⟩ := hkey' l a b rfl hsl
  refine ⟨n, hn, fun hlen => ?_⟩
  have hk3 : (wordKinds stripL trLabel c).getD off 0 = 3 := by
    rw [hk]
    simp [wordKinds, hsl, htr l hsl]
  exact tdOracleL_normTurns_strip T X.letterOf hreaders₀ P hmate Tm _ val hval _ off n hn hk3 hlen ρ
    (hpre' l a b rfl hsl).1

end Oracle

/-! ## The unit word -/

section Unit

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H]
  {τ : H → Equiv.Perm (Σ s, Fin (R.slots s))} {act : H → R.Perms → R.Perms}
  (hact : ∀ t g, τ t * R.slotSigma g = R.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)

/-- **The unit word reads the unit label** in `G ⋊ H`, when the group words start with the unit word. -/
theorem pairValue_left_zero {words : List GroupWordNode} (h0 : words[0]? = some .one) (leaf : ℕ → R.Perms × H) :
    (pairValue hact hmul words leaf 0).left = 1 := by
  unfold pairValue
  rw [groupWordValue_zero_of_extendsW _ h0 (extendsW_refl words)]
  rfl

end Unit

/-! ## The conditions at the word nodes at the visits of the walk -/

section Visits

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  {R : RecordDatum L} {readers : Fin R₀.letters → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}

/-- **A condition at every word node at its right lift holds at every visit of the walk** from a visit where it holds,
at the right lift and the offset of the visit, when the walk moves the right lift over the outputs of the right arms
of the tensor products as the word nodes do (`houtP`). -/
theorem wordNodesFit_rowVisits (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms)
    (inProgram outP : CExpr R₀.signature → H) (ws' : WordProgram) {Z : Type}
    (AL : Z → LiftSelAlg R₀.letters readers R.Perms H mv)
    (HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)
    (carries : Fin R₀.signature.coupons → Bool) (island : CExpr R₀.signature → Bool)
    {Q : H → CExpr R₀.signature → ℕ → Prop} (houtP : ∀ g, outP g = EvenProg.outPC T X ws g)
    {v₀ v : RowVisit R₀.signature H Z (fun z => (AL z).Sel) d}
    (h : RowVisits code act inProgram outP ws' AL HoutL carries island v₀ v)
    (h₀ : WordNodesFit T X ws Q v₀.ρ v₀.node v₀.off) : WordNodesFit T X ws Q v.ρ v.node v.off := by
  induction h with
  | root => exact h₀
  | compL _ hn _ ih =>
      rw [hn] at ih
      exact ih.1
  | compR _ hn _ ih =>
      rw [hn] at ih
      exact ih.2
  | @tensorL v f g _ hn ih =>
      rw [hn] at ih
      show WordNodesFit T X ws Q (permLift (outP g) v.ρ) f v.off
      rw [permLift, houtP]
      exact ih.1
  | tensorR _ hn ih =>
      rw [hn] at ih
      exact ih.2

/-- **A condition at every word node at its right lift holds at every visit reached in the walk of a core** from its
root where it holds, at the right lift and the offset of the visit (`wordNodesFit_rowVisits` along the arms). -/
theorem wordNodesFit_coreReached {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type}
    [CommGroup Λ] {val : Λ →* L.Kˣ} {N q : ℕ} (Wk : CoreWalk R R₀.signature H d mv (Fin N → Fin q))
    (Ev : CoreEval Wk M hsize Λ val) (leafL : ℕ → Bool) (nC : ℕ) (carries : Fin R₀.signature.coupons → Bool)
    {Q : H → CExpr R₀.signature → ℕ → Prop} (houtP : ∀ g, Wk.outP g = EvenProg.outPC T X ws g)
    {p₀ p : CoreVisit.Of Wk × ℕ × ℕ} (h : CoreReachedAt Wk Ev leafL nC carries p₀ p)
    (h₀ : WordNodesFit T X ws Q p₀.1.row.ρ p₀.1.row.node p₀.1.row.off) :
    WordNodesFit T X ws Q p.1.row.ρ p.1.row.node p.1.row.off := by
  unfold CoreReachedAt at h
  induction h with
  | root => exact h₀
  | compL _ hn _ ih =>
      rw [hn] at ih
      exact ih.1
  | compR _ hn _ ih =>
      rw [hn] at ih
      exact ih.2
  | @tensorL v f g _ hn ih =>
      rw [hn] at ih
      show WordNodesFit T X ws Q (permLift (Wk.outP g) v.1.row.ρ) f v.1.row.off
      rw [permLift, houtP]
      exact ih.1
  | tensorR _ hn ih =>
      rw [hn] at ih
      exact ih.2

end Visits

/-! ## The outer words of a word subdivision and the words of the key node -/

section Outer

open SymPlGH.NativeOwner

/-- **The outer words of a word subdivision on the enlarged leg are the far word and its dual** (Lemma 14.37): when the
target of the strip coupon is the left outer word, the source and the right outer word, the outer words of equal
lengths, the source the enlarged leg and the target `F`, the leg and `Fᵛ`. -/
theorem stripOuter_of_ports {n : ℕ} {S : CouponSignature n} {ws : WordProgram} {l : ℕ} {a b w₁ w₂ : ℕ × Bool}
    {Cc : CExpr S} {A : ℕ} {F : Word}
    (hsw : StripWords ws (CExpr.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))))
    (ha : portWordAt ws a = enlargedLegWord A)
    (hb : portWordAt ws b = F ++ (enlargedLegWord A ++ WordNode.dualWord F)) :
    portWordAt ws w₁ = F ∧ portWordAt ws w₂ = WordNode.dualWord F := by
  obtain ⟨h1, h2⟩ := hsw
  rw [hb, ha] at h1
  have hl : (portWordAt ws w₁).length = F.length := by
    have := congrArg List.length h1
    simp only [List.length_append, length_dualWord] at this
    omega
  obtain ⟨e1, e2⟩ := List.append_inj h1.symm hl
  exact ⟨e1, List.append_cancel_left e2⟩

/-- **The words of the key node of a strip value** (Lemma 14.37): when the letters of the value reading `n` forward and
then as its dual are those of a word `F` and of its dual, `n` reads the letters of `F` forward, and its port word in the
orientation `true` has the letters of `Fᵛ`. -/
theorem keyWords_of_letters {L : ExactFieldPresentation} {R₀ : RecordDatum L} {G : Type} (lo : Letter → Fin R₀.letters)
    (P : DecoProgram) (n : ℕ) (x : G) {F : Word}
    (h : decoSelLetters lo P (DecoSel.cat (R := R₀) (.ref n x true) (.ref n x false)) =
      (F ++ WordNode.dualWord F).map lo) :
    ((decoWordAt P n true).map Prod.fst).map lo = F.map lo ∧
      (portWordAt (eraseDecorated P) (n, true)).map lo = (WordNode.dualWord F).map lo := by
  simp only [decoSelLetters, List.map_append] at h
  have hl : (((decoWordAt P n true).map Prod.fst).map lo).length = (F.map lo).length := by
    have := congrArg List.length h
    simp only [List.length_append, List.length_map, length_decoWordAt, length_dualWord] at this ⊢
    omega
  obtain ⟨e1, e2⟩ := List.append_inj h hl
  refine ⟨e1, ?_⟩
  rw [portWordAt_eraseDecorated P n true]
  exact e2

end Outer

/-! ## The outer words at the reached nodes of an island core -/

section Reached

open SymPlGH.Evaluation.Odd.Record (EnlargedC IslandCoreC isLocalC isStripC isLeafC ProbeWords StripWords
  WalkVisits CoreReached CoreReachedAt)

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram) (closeL localL stripL leafL : ℕ → Bool)

variable {ws closeL localL stripL leafL}

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}

end Reached

end SymPlGH.Record.Direct
