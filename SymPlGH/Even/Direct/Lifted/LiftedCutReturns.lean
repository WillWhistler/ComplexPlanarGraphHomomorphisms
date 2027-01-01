module

public import SymPlGH.Even.Direct.Lifted.LiftedStrandCompatCuts
public import SymPlGH.Even.Direct.Lifted.LiftedElimSlots
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandAgree

/-!
# The returns of the cut circles at the lifts

Lemmas 14.34 and 14.37, read at the lifts.

The cut pairs of the read caps of an expression are the pairs of turn slots `(tb + k, tb + 2n - 1 - k)` of a read cap
of a word of length `n` at the turn base `tb` whose first slot lies in `free` (`CutPairs`). A reading compatible off
`free` whose turn tuple is diagonal at the cut pairs is compatible (`strandCompatibleCL_of_CFL_pairs`).

A state in order off its cut pairs is in order (`elimStateOKL_of_FL_cuts`), with no condition on the values: at every
cut pair one slot is the slot of a cut, read by a carried variable at every reading compatible off the pairs, and the
oracle holds at the other slot, the return, the position of a carried letter at that variable. A carried position
reads the slot of its variable (`CarriedSlotsL`), so at a reading at which every carried position holds, the oracle
turn tuple holds the value of the variable at both slots of the pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section Pairs

variable {R₀ : RecordDatum L} (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R₀.signature.coupons → Bool) (free : List ℕ)

/-- **The cut pairs of the read caps satisfy `Pr`**, for an expression whose turn slots start at `tb`: at a read cap of
a word of length `n` at the base `tb`, every pair `(tb + k, tb + 2n - 1 - k)` with `k < n` and `tb + k` in `free`; the
slots of the factors of a composite off the occurrence reads and of a tensor product follow each other. -/
def CutPairs (Pr : ℕ → ℕ → Prop) : CExpr R₀.signature → ℕ → Prop
  | .cap q, tb => turnCoords X letterCup ws (.cap q) ≠ [] → ∀ k < (portWordAt ws q).length, tb + k ∈ free →
      Pr (tb + k) (tb + ((portWordAt ws q).length + (portWordAt ws q).length - 1 - k))
  | .comp f g, tb => (occReadNode carries f g || occReadLeg carries f g) = false →
      CutPairs Pr f tb ∧ CutPairs Pr g (tb + nTurns X ws letterCup f)
  | .tensor f g, tb => CutPairs Pr f tb ∧ CutPairs Pr g (tb + nTurns X ws letterCup f)
  | _, _ => True

variable {X ws letterCup carries free}

/-- **The cut pairs satisfy a weaker relation.** -/
theorem cutPairs_mono {Pr Qr : ℕ → ℕ → Prop} (hPQ : ∀ s s', Pr s s' → Qr s s') :
    ∀ (c : CExpr R₀.signature) (tb : ℕ), CutPairs X ws letterCup carries free Pr c tb →
      CutPairs X ws letterCup carries free Qr c tb
  | .occ _, _, h => h
  | .read _, _, h => h
  | .select _, _, h => h
  | .identity _, _, h => h
  | .table _ _ _, _, h => h
  | .cup _, _, h => h
  | .cap _, _, h => fun hne k hk hf => hPQ _ _ (h hne k hk hf)
  | .comp f g, tb, h => fun ho =>
      ⟨cutPairs_mono hPQ f tb (h ho).1, cutPairs_mono hPQ g _ (h ho).2⟩
  | .tensor f g, tb, h => ⟨cutPairs_mono hPQ f tb h.1, cutPairs_mono hPQ g _ h.2⟩

end Pairs

section CompatPairs

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (free : List ℕ) (tg : List (Fin d))

/-- **A reading at a lift compatible off the pairs `free`, diagonal at the cut pairs, is compatible**: its turn
tuple is the tuple `tg` from the base `tb` on, and `tg` holds one value at both slots of every cut pair. -/
theorem strandCompatibleCL_of_CFL_pairs : ∀ (ρ : H) (c : CExpr R₀.signature) (tb : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount),
    T.StrandCompatibleCFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free ρ c tb y t σ →
    CutPairs X ws letterCup carries free (fun s s' => slotVal tg s = slotVal tg s') c tb →
    (∀ i < t.length, slotVal t i = slotVal tg (tb + i)) →
      T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t σ
  | _, .occ _, _, _, _, _, h, _, _ => h
  | _, .read _, _, _, _, _, h, _, _ => h
  | _, .select _, _, _, _, _, h, _, _ => h
  | _, .identity _, _, _, _, _, h, _, _ => h
  | _, .table _ _ _, _, _, _, _, h, _, _ => h
  | _, .cup _, _, _, _, _, h, _, _ => h
  | _, .cap q, tb, _, t, σ, h, hP, ht => by
      simp only [LiftedLetters.StrandCompatibleCFL] at h
      simp only [LiftedLetters.StrandCompatibleCL]
      split_ifs at h ⊢ with hne
      split at h
      · rename_i tw htw
        simp only [htw]
        refine ⟨h.1, fun k hk => ?_⟩
        by_cases hf : tb + k ∈ free
        · have hlen := readsSel_length_le _ t tw htw
          have hls : ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf).length =
              (portWordAt ws q).length + (portWordAt ws q).length := by
            simp [WordNode.dualWord]
          rw [hls] at hlen
          have e1 := pos_of_readsSel _ t tw htw k (by rw [hls]; omega)
          have e2 := pos_of_readsSel _ t tw htw ((portWordAt ws q).length + (portWordAt ws q).length - 1 - k)
            (by rw [hls]; omega)
          rw [e1, e2, slotPos_eq_slotVal, slotPos_eq_slotVal, ht k (by omega), ht _ (by omega)]
          exact hP hne k hk hf
        · exact h.2 k hk hf
      · exact h.elim
  | ρ, .comp f g, tb, y, t, σ, h, hP, ht => by
      simp only [LiftedLetters.StrandCompatibleCFL] at h
      simp only [LiftedLetters.StrandCompatibleCL]
      split_ifs at h ⊢ with ho
      have ho' : (occReadNode carries f g || occReadLeg carries f g) = false := by simpa using ho
      refine ⟨strandCompatibleCL_of_CFL_pairs ρ f tb _ _ _ h.1 (hP ho').1 fun i hi => ?_,
        strandCompatibleCL_of_CFL_pairs ρ g _ _ _ _ h.2 (hP ho').2 fun i hi => ?_⟩
      · rw [List.length_take] at hi
        rw [slotVal_take t (show i < nTurns X ws letterCup f by omega), ht i (by omega)]
      · rw [List.length_drop] at hi
        rw [slotVal_drop, ht _ (by omega), Nat.add_assoc]
  | ρ, .tensor f g, tb, y, t, σ, h, hP, ht => by
      simp only [LiftedLetters.StrandCompatibleCFL] at h
      refine ⟨strandCompatibleCL_of_CFL_pairs _ f tb _ _ _ h.1 hP.1 fun i hi => ?_,
        strandCompatibleCL_of_CFL_pairs ρ g _ _ _ _ h.2 hP.2 fun i hi => ?_⟩
      · rw [List.length_take] at hi
        rw [slotVal_take t (show i < nTurns X ws letterCup f by omega), ht i (by omega)]
      · rw [List.length_drop] at hi
        rw [slotVal_drop, ht _ (by omega), Nat.add_assoc]

end CompatPairs

section CutOwners

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (P : DecoProgram) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT)
  (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (addr : ℕ → ℕ)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)
  (cl : H → ℕ × ℕ × Bool → mr.M → mr.Lift) (free : List ℕ)

/-- **The slot `s` is the slot of a cut read by the carried variable of `e`** (Lemma 14.36): at every reading at a lift
by admissible values compatible off the pairs `free`, with one value per turn slot, the turn tuple holds at `s` the
value of the variable of `e`. -/
def CutReadL (x : NodeWG R₀.signature R₀) (s : ℕ) (e : AccTerm × (ℕ × ℕ × Bool) × ℕ) : Prop :=
  ∀ (ρ : H) (leaf fr : ℕ → mr.M) (y t : List (Fin d)), Adm ρ x.1 leaf fr → Rd ρ leaf x.1 y →
    t.length = nTurns X ws letterCup x.1 →
    T.StrandCompatibleCFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free ρ x.1 0 y t [] →
      slotVal t s = slotVal y e.2.2

/-- **The oracle holds at the slot `s` the position of the carried letter of `e`** (Lemma 14.34, the return of a cut
circle): at every right lift and admissible values, the letter at the coordinate of `e`, read at its carried lift under
its member, has the position that the oracle turn tuple holds at `s`. -/
def RetOracleL (x : NodeWG R₀.signature R₀) (s : ℕ) (e : AccTerm × (ℕ × ℕ × Bool) × ℕ) : Prop :=
  ∀ (ρ : H) (leaf fr : ℕ → mr.M), Adm ρ x.1 leaf fr →
    ∃ u : DecoLetter, (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some u ∧
      ((mr.sel (cl ρ e.2.1 (e.1.eval leaf fr)) (e.1.eval leaf fr) u).2 : ℕ) =
        slotVal (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x) x.1 0) s

/-- **A state in order off its cut pairs is in order** (Lemma 14.34): a state in order off the pairs
`free` at carried positions `ER` among its carried positions, whose carried positions read the slots of their
variables, and at every cut pair of whose read caps one slot is the slot of a cut read by a carried variable and the
oracle holds at the other slot the position of a carried letter at that variable. -/
theorem elimStateOKL_of_FL_cuts {ρ : H} {ER : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)} {row : List (ℕ × Bool)}
    {x : NodeWG R₀.signature R₀}
    (h : ElimStateOKFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs
      addr Rd Cr ρ free ER row x)
    (hsub : ∀ e ∈ ER, e ∈ x.2.2.2) (hslots : CarriedSlotsL P mr cl Cr)
    (hcuts : CutPairs X ws letterCup carries free (fun s s' => ∃ e ∈ x.2.2.2,
      (CutReadL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF mr Adm Rd free x s' e ∧
        RetOracleL hr outP P mr Adm wv cl x s e) ∨
      (CutReadL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF mr Adm Rd free x s e ∧
        RetOracleL hr outP P mr Adm wv cl x s' e)) x.1 0) :
    ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr
      Rd Cr ρ row x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun leaf fr y hA hR hC => ?_⟩
  obtain ⟨c1, c2, c3⟩ := h6 leaf fr y hA hR fun e he => hC e (hsub e he)
  refine ⟨strandCompatibleCL_of_CFL_pairs T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
    free _ ρ x.1 0 y _ [] c1 (cutPairs_mono (fun s s' hss => ?_) x.1 0 hcuts) fun i _ => by rw [Nat.zero_add],
    c2, c3⟩
  have hlenO : (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x) x.1 0).length =
      nTurns X ws letterCup x.1 := by
    rw [length_oracleTurns_of_fitsL outP ρ x.1 0 (h5 leaf fr hA), nTurns, length_wordCoords]
  -- at a cut pair: the cut slot holds the variable, and so does the return through its carried letter
  have key : ∀ a b e, e ∈ x.2.2.2 →
      CutReadL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF mr Adm Rd free x a e →
      RetOracleL hr outP P mr Adm wv cl x b e →
      slotVal (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x) x.1 0) a =
        slotVal (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x) x.1 0) b := by
    intro a b e he hcut hret
    obtain ⟨u, hu, hv⟩ := hret ρ leaf fr hA
    rw [hcut ρ leaf fr y _ hA hR hlenO c1, ← hv, hslots ρ x.1 y e.2.1 e.2.2 _ u (hC e he) hu]
  obtain ⟨e, he, ⟨hcut, hret⟩ | ⟨hcut, hret⟩⟩ := hss
  · exact (key s' s e he hcut hret).symm
  · exact key s s' e he hcut hret

end CutOwners

end SymPlGH.Record.Direct
