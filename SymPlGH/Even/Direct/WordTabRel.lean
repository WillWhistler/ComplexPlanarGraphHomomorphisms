module

public import SymPlGH.Even.Direct.WordTabWiring

/-!
# The relations of the fold at the word tables

Lemma 14.36 with Section 12: the relations of the support fold are the relations of its
definitions (`FoldRel`). At the definitions of the word tables, placed after the fibres of the readings of the three
segments of labels:

* `denotesAt_foldRel_at`: **a list of definitions placed inside the definitions of a fold denotes the relations of the
  fold** at its place, when its pieces name earlier definitions and no base relation and its fibres are earlier;
* `wordTabs_denotesAt_pre`: the definitions of the word tables denote the relations of the fold of `pre`;
* `wordTabs_rel_tab`: **the relation of the fold at the index of a key is the table of the key** (under the laws of the
  word tables of the typed program);
* `wordTabs_rel_preserved`: **the relations of the fold at the definitions of the word tables are preserved**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation (DenotesAt Denotes FoldRel foldRels FoldDefRel DefRel FramePieceRel foldRel_eq
  foldDefRel_none getD_foldRels_take FoldDefs foldRel_eq_of_denote)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open PlanarCounting.Statement (ExactFieldPresentation)

section At

variable {n d r : ℕ} (dom : (Fin n → Fin d) → Prop) (lab : ℕ → (Fin n → Fin d) → Fin r)

/-- **A list of definitions placed inside the definitions of a fold denotes the relations of the fold** at its place
Section 12, when its pieces name earlier definitions and no base relation and its fibres are earlier. -/
theorem denotesAt_foldRel_at {pre l : FoldDefs r} {base : ℕ}
    (hl : ∀ i (h : i < l.length), ∃ h' : base + i < pre.length, pre[base + i] = l[i])
    (hrefs : ∀ i (h : i < l.length), ∀ pc ∈ l[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < base + i)
    (hfib : ∀ i (h : i < l.length), l[i].2 = none) :
    DenotesAt dom lab base l (FoldRel dom (fun _ _ => False) lab pre) := by
  refine ⟨hrefs, fun i h ref href => by rw [hfib i h] at href; exact absurd href (by simp), fun i h hn z => ?_,
    fun i h ref href z => by rw [hfib i h] at href; exact absurd href (by simp)⟩
  obtain ⟨h', he⟩ := hl i h
  rw [foldRel_eq dom _ lab pre h', he]
  have hpcs : l[i] = (l[i].1, none) := by rw [← hn]
  rw [hpcs, foldDefRel_none]
  unfold DefRel FramePieceRel
  constructor
  · rintro ⟨pc, hpc, hd, -, hj⟩
    refine ⟨hd, pc, hpc, fun j hj' => ?_⟩
    have hlt := (hrefs i h pc hpc).2 j hj'
    have := hj j hj'
    rwa [getD_foldRels_take dom _ lab pre (Nat.le_of_lt h') hlt] at this
  · rintro ⟨hd, pc, hpc, hj⟩
    refine ⟨pc, hpc, hd, fun b hb => ?_, fun j hj' => ?_⟩
    · rw [(hrefs i h pc hpc).1] at hb
      exact absurd hb List.not_mem_nil
    · have hlt := (hrefs i h pc hpc).2 j hj'
      rw [getD_foldRels_take dom _ lab pre (Nat.le_of_lt h') hlt]
      exact hj j hj'

/-- **The relations of a fold at a prefix denoted by two lists placed one after the other** are the denoted relations
Section 12, whatever definitions follow. -/
theorem foldRel_eq_of_denotesAt_two {fib l rest : FoldDefs r} {rel : ℕ → (Fin n → Fin d) → Prop}
    (H₁ : DenotesAt dom lab 0 fib rel) (H₂ : DenotesAt dom lab fib.length l rel) :
    ∀ j < fib.length + l.length, FoldRel dom (fun _ _ => False) lab (fib ++ l ++ rest) j = rel j := by
  have H₂' : DenotesAt dom lab (0 + fib.length) l rel := by rwa [Nat.zero_add]
  have H := SymPlGH.Evaluation.Summation.denotes_of_denotesAt (H₁.append H₂')
  intro j hj
  rw [SymPlGH.Evaluation.Odd.Record.foldRel_append_of_lt dom _ lab _ _ (by rw [List.length_append]; exact hj)]
  exact foldRel_eq_of_denote H j (by rw [List.length_append]; exact hj)

end At

/-! ## The definitions of the fibres -/

section Fibres

variable {A : Type} {r : ℕ} (code : A → Fin r) (rds : List (ℕ × List A))

/-- **The pieces of the definitions of the fibres name no definition and no base relation.** -/
theorem fibreDefs_refs : ∀ i (h : i < (fibreDefs code rds).length), ∀ pc ∈ (fibreDefs code rds)[i].1,
    pc.1 = [] ∧ ∀ j ∈ pc.2, j < i := by
  intro i h pc hpc
  rcases i with _ | _ | i
  · simp only [fibreDefs, List.getElem_cons_zero, List.mem_singleton] at hpc
    subst hpc
    exact ⟨rfl, fun j hj => absurd hj List.not_mem_nil⟩
  · simp [fibreDefs] at hpc
  · have hmem : (fibreDefs code rds)[i + 2] ∈
        rds.flatMap fun lv => lv.2.map fun a => (([] : List SymPlGH.Evaluation.Summation.FramePiece), some (0, lv.1,
          code a)) := by
      simp only [fibreDefs, List.getElem_cons_succ]
      exact List.getElem_mem _
    obtain ⟨lv, -, a, -, e⟩ := mem_fibreDefs_tail code hmem
    rw [e] at hpc
    exact absurd hpc List.not_mem_nil

/-- **The fibres of the definitions of the fibres are of the domain, an earlier definition.** -/
theorem fibreDefs_fibreEarlier : ∀ i (h : i < (fibreDefs code rds).length), ∀ ref ∈ (fibreDefs code rds)[i].2,
    ref.1 < i := by
  intro i h ref href
  rcases i with _ | _ | i
  · simp [fibreDefs] at href
  · simp [fibreDefs] at href
  · have hmem : (fibreDefs code rds)[i + 2] ∈
        rds.flatMap fun lv => lv.2.map fun a => (([] : List SymPlGH.Evaluation.Summation.FramePiece), some (0, lv.1,
          code a)) := by
      simp only [fibreDefs, List.getElem_cons_succ]
      exact List.getElem_mem _
    obtain ⟨lv, -, a, -, e⟩ := mem_fibreDefs_tail code hmem
    rw [e] at href
    rw [Option.mem_def, Option.some.injEq] at href
    subst href
    omega

end Fibres

/-! ## The tables at the indices of the keys -/

section Sem

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) {G : Type} {nH nG : ℕ}
  (eH : H ≃ Fin nH) (eG : G ≃ Fin nG) (P : DecoProgram) (L0 : ℕ) {N q : ℕ}
  (sem : ℕ → Bool → H → G → Fin M.blocks → Fin VC.classes → (Fin N → Fin q) → Prop)
  (other : ℕ → (Fin N → Fin q) → Prop)

open Classical in
/-- **The relations of the keys of the word tables at their indices**, and `other` at the other indices. -/
def TabSem (j : ℕ) : (Fin N → Fin q) → Prop :=
  if h : ∃ k : ℕ × (Bool × H × G × Fin M.blocks × Fin VC.classes), k.1 < P.length ∧
      j = tabIdx VC eH eG L0 k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2 then
    sem (Classical.choose h).1 (Classical.choose h).2.1 (Classical.choose h).2.2.1 (Classical.choose h).2.2.2.1
      (Classical.choose h).2.2.2.2.1 (Classical.choose h).2.2.2.2.2
  else other j

/-- The table semantics at a table index is the given semantics. -/
theorem tabSem_tabIdx {i : ℕ} (hi : i < P.length) (b : Bool) (l : H) (m : G) (c : Fin M.blocks)
    (K : Fin VC.classes) : TabSem VC eH eG P L0 sem other (tabIdx VC eH eG L0 i b l m c K) = sem i b l m c K := by
  have h : ∃ k : ℕ × (Bool × H × G × Fin M.blocks × Fin VC.classes), k.1 < P.length ∧
      tabIdx VC eH eG L0 i b l m c K = tabIdx VC eH eG L0 k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2 :=
    ⟨(i, (b, l, m, c, K)), hi, rfl⟩
  unfold TabSem
  rw [dite_eq_left h]
  have hs := (Classical.choose_spec h).2
  generalize Classical.choose h = k at hs ⊢
  obtain ⟨e₁, e₂⟩ := tabIdx_injective VC eH eG L0 hs
  obtain ⟨k₁, b', l', m', c', K'⟩ := k
  simp only [Prod.mk.injEq] at e₂
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e₂
  simp only at e₁
  rw [e₁]

/-- The table semantics below the base is the other semantics. -/
theorem tabSem_of_lt {j : ℕ} (hj : j < L0) : TabSem VC eH eG P L0 sem other j = other j := by
  unfold TabSem
  rw [dite_eq_right]
  rintro ⟨k, -, rfl⟩
  have := le_tabIdx VC eH eG L0 k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2
  omega

end Sem

/-! ## The relations of the fold at the word tables -/

section Pre

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  [Fintype (RT.Perms ⋊[actHom hτ.act hτ.mul] H)] {Context : Type} {bits : BitEncoding Context} {q r : ℕ}
  (arity : Context → ℕ) (PP PTP : Program Context DecoProgram bits decoProgramBits)
  (LTP : Program Letter (Fin RT.letters) (prodBitEncoding NB BB) (finBitEncoding RT.letters))
  (SNP : Program (((Context × (ℕ × ℕ)) × Fin R₀.letters) × List (Fin q)) ℕ
    (prodBitEncoding (prodBitEncoding (prodBitEncoding bits (prodBitEncoding NB NB)) (finBitEncoding R₀.letters))
      (listBitEncoding (finBitEncoding q))) NB)
  {eA : BitEncoding (RT.Perms × H)} (PVP : Program ((Context × ℕ) × List (Fin q)) (RT.Perms × H)
    (labelTupleBits bits q) eA)
  (κ : Context → ℕ → H) (D₀ : ∀ x, (Fin (arity x) → Fin q) → DecoReading R₀)
  (pv : ∀ x, (Fin (arity x) → Fin q) → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
  (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r)
  (ι : RT.Perms × H ≃ RT.Perms ⋊[actHom hτ.act hτ.mul] H) (pairVal : RT.Perms ⋊[actHom hτ.act hτ.mul] H → Fin r)
  (dflt : Fin r) (hLT : ∀ y, LTP.run y = loT y)
  (hSN : ∀ x (z : Fin (arity x) → Fin q) lab a,
    ((D₀ x z).start lab a : ℕ) = SNP.run (((x, lab), a), List.ofFn z) % R₀.readerCount a)
  (hPV : ∀ x (z : Fin (arity x) → Fin q) g, PVP.run ((x, g), List.ofFn z) = ι.symm (pv x z g))
  (K F : LabelSegment bits q r arity) (st : Context → ℕ × ℕ → H × Fin R₀.letters) (tw : Context → ℕ → H)
  (Γ : Context → Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {M : MoritaLines RT laws} (VC : WordClasses T M)
  (reached : H → Fin M.blocks → Prop) {nH nG : ℕ} (eH : H ≃ Fin nH) (eG : RT.Perms ⋊[actHom hτ.act hτ.mul] H ≃ Fin nG)
  (D : (x : Context) → (Fin (arity x) → Fin q) → Prop)

set_option hygiene false in
/-- The segment of the word tables. -/
local notation "𝒲" => wordTabSegment loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt hLT
  hSN hPV

/-- **The definitions of the word tables at a context**, after the fibres of the readings of the three segments. -/
def wordTabsDefs (x : Context) : FoldDefs r :=
  tabDefs VC eH eG (typedDecoProgram T lo tl (PP.run x))
    (tabNodeLift T.σ (fun y => untyped (loT y)) (typedDecoProgram T lo tl (PP.run x)))
    (typedTabOk T lo (st x) (tw x) (PP.run x) (Γ x) reached) (fun m => m.left)
    (Finset.univ : Finset (Σ a : Fin RT.letters, Fin (RT.readerCount a))).toList
    (Finset.univ : Finset (RT.Perms ⋊[actHom hτ.act hτ.mul] H)).toList slotVal pairVal
    ((labelsFibreLenProgram 𝒲 K F).run x)

set_option hygiene false in
/-- The definitions of the word tables at a context. -/
local notation "𝒯" => wordTabsDefs lo tl loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt
  hLT hSN hPV K F st tw Γ VC reached eH eG

/-- **The definitions of the word tables denote the relations of the fold** (Section 12) at their place, after the
fibres of the readings of the three segments, whatever definitions follow. -/
theorem wordTabs_denotesAt_pre (x : Context) (hPT : PTP.run x = typedDecoProgram T lo tl (PP.run x))
    (rest : FoldDefs r) :
    DenotesAt (D x) (labelsLab 𝒲 K F x) ((labelsFibreLenProgram 𝒲 K F).run x) (𝒯 x)
      (FoldRel (D x) (fun _ _ => False) (labelsLab 𝒲 K F x)
        (fibreDefs id (labelsRds 𝒲 K F x) ++ 𝒯 x ++ rest)) := by
  have hL0 := length_fibreDefs_labels 𝒲 K F x
  refine denotesAt_foldRel_at (D x) (labelsLab 𝒲 K F x) (fun i h => ⟨?_, ?_⟩)
    (tabDefs_refs VC eH eG _ _ _ _ _ _ _ _ _ ?_) (tabDefs_fibre VC eH eG _ _ _ _ _ _ _ _ _)
  · rw [List.length_append, List.length_append, ← hL0]
    omega
  · rw [List.getElem_append_left (by rw [List.length_append, ← hL0]; omega)]
    rw [List.getElem_append_right (by rw [← hL0]; omega)]
    congr 1
    rw [← hL0]
    omega
  · rw [← hL0, labelsRds_wordTabs loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt hLT
      hSN hPV K F hPT]
    exact length_fibreDefs_le_append id _ _

/-- **The relation of the fold at the index of a key is the table of the key** (Section 12): under the
laws of the word tables of the typed program, whatever definitions follow the word tables. -/
theorem wordTabs_rel_tab [RT.PrincipalReaders] (x : Context)
    (hPT : PTP.run x = typedDecoProgram T lo tl (PP.run x))
    (hslotVal : Function.Injective slotVal) (hpairVal : Function.Injective pairVal)
    (hmate : ∀ y, T.σ (lo (dualLetter y)) = (T.σ (lo y))⁻¹)
    (hdual : ∀ y l, tl (dualLetter y) (T.σ (lo y) * l) = dualLetter (tl y l))
    (hlo : ∀ y l, loT (tl y l) = T.lo l (lo y)) (hun : ∀ y l, untyped (loT (tl y l)) = lo y)
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (hpos : ∀ a, 0 < readers a)
    (hpvr : ∀ z h, (pv x z h).right = tw x h)
    (hκ : ∀ i u, TypesNode T lo (st x) (tw x) (PP.run x) i u → TypesNode T lo (st x) (tw x) (PP.run x) i (κ x i))
    (hpvΓ : ∀ z h, D x z → pv x z h ∈ Γ x) (hrep : ∀ K', reached (VC.rep K').1 (VC.rep K').2)
    (hvis : ∀ l c, reached l c → (VC.classOf l c).isSome)
    (rest : FoldDefs r) {i : ℕ} (hi : i < (typedDecoProgram T lo tl (PP.run x)).length) (b : Bool) (l : H)
    (m : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (c : Fin M.blocks) (K' : Fin VC.classes) :
    FoldRel (D x) (fun _ _ => False) (labelsLab 𝒲 K F x) (fibreDefs id (labelsRds 𝒲 K F x) ++ 𝒯 x ++ rest)
        (tabIdx VC eH eG ((labelsFibreLenProgram 𝒲 K F).run x) i b l m c K') = fun z =>
      typedTabOk T lo (st x) (tw x) (PP.run x) (Γ x) reached i b l m c = true ∧
        wordTab VC (typedDecoProgram T lo tl (PP.run x))
          (typedRd loT hτ (PP.run x) untyped hcount (κ x) (D₀ x) (pv x)) (D x)
          (tabNodeLift T.σ (fun y => untyped (loT y)) (typedDecoProgram T lo tl (PP.run x))) i b l m.left c K' z := by
  have hL0 := length_fibreDefs_labels 𝒲 K F x
  let sem : ℕ → Bool → H → RT.Perms ⋊[actHom hτ.act hτ.mul] H → Fin M.blocks → Fin VC.classes →
      (Fin (arity x) → Fin q) → Prop := fun i b l m c K' z =>
    typedTabOk T lo (st x) (tw x) (PP.run x) (Γ x) reached i b l m c = true ∧
      wordTab VC (typedDecoProgram T lo tl (PP.run x))
        (typedRd loT hτ (PP.run x) untyped hcount (κ x) (D₀ x) (pv x)) (D x)
        (tabNodeLift T.σ (fun y => untyped (loT y)) (typedDecoProgram T lo tl (PP.run x))) i b l m.left c K' z
  let other := FoldRel (D x) (fun _ _ => False) (labelsLab 𝒲 K F x)
    (fibreDefs id (labelsRds 𝒲 K F x) ++ 𝒯 x ++ rest)
  have hbelow : ∀ j < (fibreDefs id (labelsRds 𝒲 K F x)).length,
      TabSem VC eH eG (typedDecoProgram T lo tl (PP.run x)) ((labelsFibreLenProgram 𝒲 K F).run x) sem other j =
        FoldRel (D x) (fun _ _ => False) (labelsLab 𝒲 K F x) (fibreDefs id (labelsRds 𝒲 K F x)) j := by
    intro j hj
    rw [tabSem_of_lt VC eH eG _ _ sem other (by rw [← hL0]; exact hj)]
    show FoldRel _ _ _ (fibreDefs id (labelsRds 𝒲 K F x) ++ 𝒯 x ++ rest) j = _
    rw [foldRel_append_of_lt (D x) _ _ _ _ (by rw [List.length_append]; omega),
      foldRel_append_of_lt (D x) _ _ _ _ hj]
  have H₁ : DenotesAt (D x) (labelsLab 𝒲 K F x) 0 (fibreDefs id (labelsRds 𝒲 K F x))
      (TabSem VC eH eG (typedDecoProgram T lo tl (PP.run x)) ((labelsFibreLenProgram 𝒲 K F).run x) sem other) :=
    SymPlGH.Evaluation.Summation.denotesAt_foldRel (fibreDefs_refs id _) (fibreDefs_fibreEarlier id _) hbelow
  have H₂ : DenotesAt (D x) (labelsLab 𝒲 K F x) (fibreDefs id (labelsRds 𝒲 K F x)).length (𝒯 x)
      (TabSem VC eH eG (typedDecoProgram T lo tl (PP.run x)) ((labelsFibreLenProgram 𝒲 K F).run x) sem other) := by
    rw [hL0]
    exact wordTabs_denotesAt loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt hLT hSN hPV
      K F st tw Γ VC reached eH eG D x hPT hslotVal hpairVal hbelow
      (fun i hi b l m c K' => tabSem_tabIdx VC eH eG _ _ sem other hi b l m c K') hmate hdual hlo hun hsd hpos hpvr
      hκ hpvΓ hrep hvis
  have hlt : tabIdx VC eH eG ((labelsFibreLenProgram 𝒲 K F).run x) i b l m c K' <
      (fibreDefs id (labelsRds 𝒲 K F x)).length + (𝒯 x).length := by
    have h1 := tabIdx_lt VC eH eG ((labelsFibreLenProgram 𝒲 K F).run x) i b l m c K'
    have h2 : (i + 1) * tabWidth VC nH nG ≤ (typedDecoProgram T lo tl (PP.run x)).length * tabWidth VC nH nG :=
      Nat.mul_le_mul_right _ hi
    have h3 : (𝒯 x).length = (typedDecoProgram T lo tl (PP.run x)).length * tabWidth VC nH nG := length_tabDefs ..
    rw [h3, hL0]
    omega
  rw [foldRel_eq_of_denotesAt_two (D x) (labelsLab 𝒲 K F x) (rest := rest) H₁ H₂ _ hlt]
  exact tabSem_tabIdx VC eH eG _ _ sem other hi b l m c K'

/-- **The relations of the fold at the definitions of the word tables are preserved** (Lemma 14.36 of (a)): under the
laws of the word tables and the hypotheses of `typedTab_preserved`, whatever definitions follow the word tables. -/
theorem wordTabs_rel_preserved [RT.PrincipalReaders] (x : Context)
    (hPT : PTP.run x = typedDecoProgram T lo tl (PP.run x))
    (hslotVal : Function.Injective slotVal) (hpairVal : Function.Injective pairVal)
    (hmate : ∀ y, T.σ (lo (dualLetter y)) = (T.σ (lo y))⁻¹)
    (hdual : ∀ y l, tl (dualLetter y) (T.σ (lo y) * l) = dualLetter (tl y l))
    (hlo : ∀ y l, loT (tl y l) = T.lo l (lo y)) (hun : ∀ y l, untyped (loT (tl y l)) = lo y)
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (hpos : ∀ a, 0 < readers a)
    (hpvr : ∀ z h, (pv x z h).right = tw x h)
    (hκ : ∀ i u, TypesNode T lo (st x) (tw x) (PP.run x) i u → TypesNode T lo (st x) (tw x) (PP.run x) i (κ x i))
    (hpvΓ : ∀ z h, D x z → pv x z h ∈ Γ x) (hrep : ∀ K', reached (VC.rep K').1 (VC.rep K').2)
    (hvis : ∀ l c, reached l c → (VC.classOf l c).isSome)
    (hq : RT.slotWidth ≤ q) {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
    (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label) (hDp : PreservesRelation op (D x))
    (hΓc : ∀ g ∈ Γ x, hop.Commutes (pairList hτ hq g, pairList hτ hq g, pairList hτ hq g, pairList hτ hq g))
    (hword : ∀ h (z₁ z₂ z₃ : Fin (arity x) → Fin q), D x z₁ → D x z₂ → D x z₃ →
      hop.Commutes (pairList hτ hq (pv x z₁ h), pairList hτ hq (pv x z₂ h), pairList hτ hq (pv x z₃ h),
        pairList hτ hq (pv x (fun i => op (z₁ i) (z₂ i) (z₃ i)) h)))
    (hstart : StartsCombine hq op (D x) (D₀ x) fun lab => RT.letterSort (T.lo (st x lab).1 (st x lab).2))
    (htest : ∀ (W : List (Fin R₀.letters)) (ρ : H) (c : Fin M.blocks) (K' : Fin VC.classes), reached ρ c →
      (∀ y ∈ T.word W (leftLift T.σ W ρ), M.isLine y) →
      PreservesRelation op fun t : Fin (T.word W (leftLift T.σ W ρ)).length → Fin q =>
        ∃ pos, t = posCode hq (T.word W (leftLift T.σ W ρ)) pos ∧
          (M.leftOf (selectedAt (T.word W (leftLift T.σ W ρ)) pos) c).bind (VC.classOf (leftLift T.σ W ρ)) =
            some K')
    (rest : FoldDefs r) :
    ∀ j < (𝒯 x).length, PreservesRelation op (FoldRel (D x) (fun _ _ => False) (labelsLab 𝒲 K F x)
      (fibreDefs id (labelsRds 𝒲 K F x) ++ 𝒯 x ++ rest) ((labelsFibreLenProgram 𝒲 K F).run x + j)) :=
  typedTabDefs_closed loT hτ (st x) (tw x) (PP.run x) (Γ x) VC reached untyped hcount (κ x) (D₀ x) (pv x) (D x) hq hop
    eH eG (Finset.univ : Finset (Σ a : Fin RT.letters, Fin (RT.readerCount a))).toList
    (Finset.univ : Finset (RT.Perms ⋊[actHom hτ.act hτ.mul] H)).toList slotVal pairVal
    ((labelsFibreLenProgram 𝒲 K F).run x) hinj hmate hdual hlo hun hsd hpos hpvr hκ hDp hΓc hword hstart htest
    (fun _ hi b l m c K' => wordTabs_rel_tab lo tl loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι
      pairVal dflt hLT hSN hPV K F st tw Γ VC reached eH eG D x hPT hslotVal hpairVal hmate hdual hlo hun hsd hpos hpvr
      hκ hpvΓ hrep hvis rest hi b l m c K')

end Pre

end SymPlGH.Record.Direct
