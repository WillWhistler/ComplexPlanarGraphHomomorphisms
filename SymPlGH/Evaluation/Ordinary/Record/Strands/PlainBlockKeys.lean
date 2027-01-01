module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainTagConds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The conditions of the collected blocks keyed on the strand lists the gate admits

See Lemma 17.27.

The conditions of the collected blocks from the tags of the coordinates (`block_keysT`) ask one coordinate of `A` on a
projector at a pair of labels and a strand of `A` with the left label to determine the coordinate. When the strands of
`A` carry matrix indices neither holds. What is used instead: the output `A` of a nonzero entry of the block at a tag
carries the strands of its input (`hAio`), the first strand of `A` with the left label keeps a coordinate on the
projector of a tag (`hAstr0`), and the grade and the index tuple of a coordinate determine it at its labels (`htotL`).
With these a nonzero entry of the union of a grade carries one coordinate of `A` (`block_U_entryG`), the union at an
input on the projector of a tag is the block at the tag (`tagBlockU_singleG`), and when the union is keyed at the
carrier on the strand lists the gate admits (`hkey`) the collected block satisfies the keyed block conditions
(`block_keysG`) and the plain atoms satisfy their conditions (`plainCondsL_of_tagsG`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section PlainBlocks

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} [NeZero n] {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ}
  (σ' : Fin T.letters → ι) {e : Fin d ≃ Fin Dp}
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  {S : Set (RefAtom (withReaders T.signature))} {kt : ℕ}
  {legs : RefAtom (withReaders T.signature) → ℕ} {idx : ∀ a, Fin (legs a) → ℕ}
  {Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ}
  (trXL : Bool → J₀ → J₀ → G) (κ : Lp.K →+* ℂ) {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  {Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)}
  {tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n}
  (lix : LineLetter N → Fin n × Fin n) {kE : Bool → Fin 4 → Prop}
  {kX : LineLetter N → Bool → Fin 6 → Prop}
  {kEv : Fin N → Fin 3 → Prop} {kOd : Fin N → Bool → Fin 4 → Prop} {kLf : Fin N → Bool → Fin 3 → Prop}

open scoped Notation.PK

omit [NeZero n] in
/-- **A nonzero entry of the union of the blocks of a collected block of a grade** carries one coordinate of `A`, as in
`block_U_entry`, when the output `A` of a nonzero entry of the block at a tag carries the strands of its input
(`hAio`) and the grade and the index tuple of a coordinate determine it at its labels (`htotL`). -/
theorem block_U_entryG (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hcomm : ∀ (z : List (Fin d)) (w : W),
      FamComm ρ Φ (someL σ') (ptAt Φ (someL σ') Pg z) (Fam z) (.block w))
    (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (hlineTup : ∀ (ℓ : LineLetter N) (s : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ))))
      (j : Fin (sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ)))),
      tupT Φ (someL σ') (sOf ρ) tup _ s j = if j.val = 0 then (lix ℓ).1 else (lix ℓ).2)
    (hPgA : ∀ v, Pg (ρ.letter .even) v = Pt (ρ.letter .even) v)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (w : W)
    (hAio : ∀ (v : Fin d) (l c : J₀)
      (o : WordIdx (pdim Φ (someL σ'))
        ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
      (i : WordIdx (pdim Φ (someL σ'))
        ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w))))),
      couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon (.block w)) [v] l c o i ≠ 0 →
        (tupStrands crd Fr tup o).drop (2 * (ρ.words w).length) = tupStrands crd Fr tup i)
    (l : J₀) (g : G)
    (o : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (i : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (hne : tagBlockU ρ roleOf tagTr Φ σ' Pt Pg Fam (ρ.coupon (.block w)) l g o i ≠ 0) :
    ∃ (v : Fin d) (s : Fin (pdim Φ (someL σ') (ρ.letter .even))),
      tagTr v = g ∧ Pt (ρ.letter .even) v s s ≠ 0 ∧
      grT Φ (someL σ') Fr.gr _ s = g ∧ coordLabels Φ (someL σ') _ s = (l, g • l) ∧
      tupStrands crd Fr tup i = List.ofFn (fun j => crd (g, tupT Φ (someL σ') (sOf ρ) tup _ s j)) ∧
      tupStrands crd Fr tup o = (ρ.words w).flatMap (fun ℓ => [crd (1, (lix ℓ).1), crd (1, (lix ℓ).2)]) ++
        List.ofFn (fun j => crd (g, tupT Φ (someL σ') (sOf ρ) tup _ s j)) := by
  unfold tagBlockU at hne
  rw [Matrix.sum_apply] at hne
  obtain ⟨v, hv, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hvg : tagTr v = g := (Finset.mem_filter.mp hv).2
  obtain ⟨s, s', q, -, -, -, hs, hsl, hst, hs', hsl', hst'⟩ :=
    block_entry ρ roleOf tagTr Φ σ' Pt Pg Fam trXL crd lix hinj hFc hcomm TC hlineTup w [v] l (g • l) o i hne'
  simp only [List.getD_cons_zero, hPgA] at hs hs'
  have hP := TC.diag_a hs
  have hP' := TC.diag_a hs'
  have hgs := TC.grade v s hP
  have hgs' := TC.grade v s' hP'
  have hst's := TC.shift _ v s' (isSortT_even ρ) hs'
  rw [hsl'] at hst's
  have hm : lab q (ρ.words w).length = l := smul_left_cancel g (by simpa [hvg] using hst's.symm)
  have hdrop := hAio v l (g • l) o i hne'
  rw [hst', List.drop_left' (length_lineStrands crd lix (ρ.words w)), hst] at hdrop
  obtain rfl : s = s' := htotL _ s s' (by rw [hsl, hsl', hm]) (hgs.trans hgs'.symm)
    (ofFn_crd_inj ρ crd hdrop).symm
  refine ⟨v, s, hvg, hP, hgs.trans hvg, hsl, ?_, ?_⟩
  · rw [hst, hgs, hvg]
  · rw [hst', hgs, hvg]

omit [NeZero n] in
/-- **The union of the blocks of a collected block of the grade of a tag at an input on the projector of the tag is its
block at the tag**, as in `tagBlockU_single`, when the grade and the index tuple of a coordinate determine it at its
labels (`htotL`). -/
theorem tagBlockU_singleG (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hcomm : ∀ (z : List (Fin d)) (w : W),
      FamComm ρ Φ (someL σ') (ptAt Φ (someL σ') Pg z) (Fam z) (.block w))
    (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (hlineTup : ∀ (ℓ : LineLetter N) (s : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ))))
      (j : Fin (sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ)))),
      tupT Φ (someL σ') (sOf ρ) tup _ s j = if j.val = 0 then (lix ℓ).1 else (lix ℓ).2)
    (hPgA : ∀ v, Pg (ρ.letter .even) v = Pt (ρ.letter .even) v)
    (hPtD : ∀ (v v' : Fin d) (s : Fin (pdim Φ (someL σ') (ρ.letter .even))),
      Pt (ρ.letter .even) v s s ≠ 0 → Pt (ρ.letter .even) v' s s ≠ 0 → v = v')
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (w : W) (v₀ : Fin d) (l : J₀)
    (o : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (i : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w)))))
    (s : Fin (pdim Φ (someL σ') (ρ.letter .even))) (hP : Pt (ρ.letter .even) v₀ s s ≠ 0)
    (hl : (coordLabels Φ (someL σ') _ s).1 = l)
    (hst : tupStrands crd Fr tup i =
      List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr _ s, tupT Φ (someL σ') (sOf ρ) tup _ s j))) :
    tagBlockU ρ roleOf tagTr Φ σ' Pt Pg Fam (ρ.coupon (.block w)) l (tagTr v₀) o i =
      couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon (.block w)) [v₀] l (tagTr v₀ • l) o i := by
  unfold tagBlockU
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_single v₀ (fun v _ hv => ?_)
    (fun h => (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim)
  by_contra hB
  obtain ⟨s', -, -, -, -, -, hs', hsl', hst', -, -, -⟩ :=
    block_entry ρ roleOf tagTr Φ σ' Pt Pg Fam trXL crd lix hinj hFc hcomm TC hlineTup w [v] l (tagTr v₀ • l) o i hB
  simp only [List.getD_cons_zero, hPgA] at hs'
  have h0 : (0 : ℕ) < sOf ρ (ρ.letter .even) := by rw [sOf_even]; omega
  have hstr := hst'.symm.trans hst
  have hg0 := (Prod.mk.inj (crd.injective (congrFun (List.ofFn_injective hstr) ⟨0, h0⟩))).1
  have st := TC.shift _ v₀ s (isSortT_even ρ) ⟨s, Or.inl hP⟩
  obtain rfl := htotL _ s' s (by rw [hsl']; exact Prod.ext hl.symm (by rw [st, hl])) hg0 (ofFn_crd_inj ρ crd hstr)
  exact hv (hPtD v v₀ s' (TC.diag_a hs') hP)

/-- **The block conditions of a collected block read off by keys from the tags of the coordinates, keyed on the strand
lists the gate admits** (Lemma 17.27): as `block_keysT`, when the output `A` of a nonzero entry of the block at a tag
carries the strands of its input (`hAio`), the first strand of `A` with the left label keeps a coordinate on the
projector of a tag (`hAstr0`), the grade and the index tuple of a coordinate determine it at its labels (`htotL`) and
the union is keyed at the carrier on the strand lists the gate admits (`hkey`). -/
theorem block_keysG [Fintype G] (par : Fin sd → ZMod 2) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hCI : CoefInclusion ρ roleOf Φ (someL σ') κ Pt Pg Fam) (hL : LineDims ρ lineR Φ (someL σ'))
    (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (hlineTup : ∀ (ℓ : LineLetter N) (s : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ))))
      (j : Fin (sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ)))),
      tupT Φ (someL σ') (sOf ρ) tup _ s j = if j.val = 0 then (lix ℓ).1 else (lix ℓ).2)
    (hRd : ∀ (z : List (Fin d)) (t : ℕ), readerKron Φ (someL σ') (ρ.letter .even)
      (readerFam Φ (someL σ') (Fam z) (ρ.letter .even) t) = Pt (ρ.letter .even) (z.getD t 0))
    (hPgA : ∀ v, Pg (ρ.letter .even) v = Pt (ρ.letter .even) v)
    (hPtD : ∀ (v v' : Fin d) (s : Fin (pdim Φ (someL σ') (ρ.letter .even))),
      Pt (ρ.letter .even) v s s ≠ 0 → Pt (ρ.letter .even) v' s s ≠ 0 → v = v')
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (hAstr0 : ∀ (v : Fin d) (s s' : Fin (pdim Φ (someL σ') (ρ.letter .even))), Pt (ρ.letter .even) v s s ≠ 0 →
      (coordLabels Φ (someL σ') _ s).1 = (coordLabels Φ (someL σ') _ s').1 →
      tupT Φ (someL σ') (sOf ρ) tup _ s ⟨0, by rw [sOf_even]; omega⟩ =
        tupT Φ (someL σ') (sOf ρ) tup _ s' ⟨0, by rw [sOf_even]; omega⟩ → Pt (ρ.letter .even) v s' s' ≠ 0)
    (hcomm : ∀ (z : List (Fin d)) (w : W),
      FamComm ρ Φ (someL σ') (ptAt Φ (someL σ') Pg z) (Fam z) (.block w))
    (w : W)
    (hAio : ∀ (v : Fin d) (l c : J₀)
      (o : WordIdx (pdim Φ (someL σ'))
        ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
      (i : WordIdx (pdim Φ (someL σ'))
        ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w))))),
      couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon (.block w)) [v] l c o i ≠ 0 →
        (tupStrands crd Fr tup o).drop (2 * (ρ.words w).length) = tupStrands crd Fr tup i)
    (hkey : ∀ (refs : TagRefs) (t : Fin kt → Fin d) (l : J₀),
      KeyedOn (· = 1) (blockPos crd (2 * (ρ.words w).length))
        (fun o i => (PK).block (ρ.coupon (.block w)) l (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1) o i)
        (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i)
        (fun ys xs => blockGate ρ lineR crd (keyFrRL tagTr (trXv tagTr trXL) κ crd PK Fr tup)
          (keyPlainML κ crd par PK Fr tup) (keyCL crd PK) w t refs l ys xs ≠ 0)) :
    PlainKeysL ρ roleOf tagTr lineR κ crd S kt Fr tup legs idx Ψ (e := e) (.block w) (1 : Fin 2)
      (fun l g => BlockCond crd g (blockCodes ρ lineR (keyCL crd PK) w l)) (blockPos crd (2 * (ρ.words w).length))
      (fun refs t => tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1)
      (fun refs t l ys xs => blockGate ρ lineR crd (keyFrRL tagTr (trXv tagTr trXL) κ crd PK Fr tup)
        (keyPlainML κ crd par PK Fr tup) (keyCL crd PK) w t refs l ys xs)
      ((PK).block (ρ.coupon (.block w))) where
  pat l g o i h := by
    rw [tagKeyBlocksP_block] at h
    obtain ⟨-, s, -, -, -, -, hst, hst'⟩ := block_U_entryG ρ roleOf tagTr Φ σ' Pt Pg Fam trXL crd lix hinj hFc
      hcomm TC hlineTup hPgA htotL w hAio l g o i h
    have h0 : (0 : ℕ) < sOf ρ (ρ.letter .even) := by rw [sOf_even]; omega
    have h1 : (1 : ℕ) < sOf ρ (ρ.letter .even) := by rw [sOf_even]; omega
    refine ⟨?_, ?_⟩
    · rw [blockCodes_lix, length_lineStrands, hst']
      have a0 := crdAt_lines_A ρ crd lix (ρ.words w) g (tupT Φ (someL σ') (sOf ρ) tup _ s) 0 h0
      have a1 := crdAt_lines_A ρ crd lix (ρ.words w) g (tupT Φ (someL σ') (sOf ρ) tup _ s) 1 h1
      rw [Nat.add_zero] at a0
      rw [a0, a1, ofFn_of_eq_two (sOf_even ρ)]
    · rw [hst, crdAt_A ρ crd g _ 0 h0, crdAt_A ρ crd g _ 1 h1, ofFn_of_eq_two (sOf_even ρ)]
  keyed := hkey
  incl l g o i := by
    rw [tagKeyBlocksP_block]
    unfold tagBlockU
    rw [Matrix.sum_apply]
    choose c hc using fun v : Fin d =>
      hCI (Fin.castAdd T.letters (ρ.coupon (.block w)), refs₀) [v] l (g • l) o i
    exact ⟨∑ v ∈ Finset.univ.filter (fun v => tagTr v = g), c v, by
      rw [map_sum]
      exact Finset.sum_congr rfl fun v _ => hc v⟩
  blk refs h t p q hlaw o i _ _ := by
    rw [tagBlock_coupon ρ roleOf Φ σ' Pt Pg Fam hΨ hFc _ refs h t p,
      last_eq_endOfP ρ roleOf tagTr lineR hinj (.block w) rfl _ refs p q hlaw, endOfP_block,
      couponBlk_block ρ roleOf Φ σ' Pt Pg Fam hinj hFc w (cfgList (refConfig (List.ofFn t, List.ofFn t) refs))
        [(refConfig (List.ofFn t, List.ofFn t) refs).1] rfl,
      tagKeyBlocksP_block]
    have h0 : (0 : ℕ) < sOf ρ (ρ.letter .even) := by rw [sOf_even]; omega
    by_cases hB : couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon (.block w))
        [(refConfig (List.ofFn t, List.ofFn t) refs).1] (p 0)
        (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1 • p 0) o i = 0
    · rw [hB]
      by_contra hR
      have hR' := Ne.symm hR
      have hU := right_ne_zero_of_mul hR'
      have hG : blockGate ρ lineR crd (keyFrRL tagTr (trXv tagTr trXL) κ crd PK Fr tup)
          (keyPlainML κ crd par PK Fr tup) (keyCL crd PK) w t refs (p 0) (tupStrands crd Fr tup o)
          (tupStrands crd Fr tup i) ≠ 0 := fun e => left_ne_zero_of_mul hR' (by rw [e, map_zero])
      obtain ⟨-, s, -, -, -, hsl, hst, -⟩ := block_U_entryG ρ roleOf tagTr Φ σ' Pt Pg Fam trXL crd lix hinj hFc
        hcomm TC hlineTup hPgA htotL w hAio (p 0) _ o i hU
      unfold blockGate at hG
      obtain ⟨s₀, hP₀, hl₀, hz₀⟩ := rdDiag_grade_supp ρ roleOf tagTr lineR Φ σ' Pt Pg Fam trXL κ crd lix
        (trXv tagTr trXL) TC hRd ⟨0, by norm_num⟩ _ (p 0) _ h0 (left_ne_zero_of_mul (right_ne_zero_of_mul hG))
      rw [hst, ofFn_of_eq_two (sOf_even ρ), List.getD_cons_zero] at hz₀
      have hz₀' := (Prod.mk.inj (crd.injective hz₀)).2
      have hPs := hAstr0 _ s₀ s hP₀ (by rw [hl₀, hsl]) hz₀'.symm
      have hst₂ : tupStrands crd Fr tup i =
          List.ofFn (fun j => crd (grT Φ (someL σ') Fr.gr _ s, tupT Φ (someL σ') (sOf ρ) tup _ s j)) := by
        rw [hst, TC.grade _ s hPs]
      rw [tagBlockU_singleG ρ roleOf tagTr Φ σ' Pt Pg Fam trXL crd lix hinj hFc hcomm TC hlineTup hPgA hPtD htotL w
        _ (p 0) o i s hPs (by rw [hsl]) hst₂] at hU
      exact hU hB
    · obtain ⟨s, -, -, -, -, -, hs, hsl, hst, -, -, -⟩ := block_entry ρ roleOf tagTr Φ σ' Pt Pg Fam trXL crd lix hinj
        hFc hcomm TC hlineTup w _ (p 0) _ o i hB
      simp only [List.getD_cons_zero, hPgA] at hs
      have hP := TC.diag_a hs
      have hU := tagBlockU_singleG ρ roleOf tagTr Φ σ' Pt Pg Fam trXL crd lix hinj hFc hcomm TC hlineTup hPgA hPtD
        htotL w _ (p 0) o i s hP (by rw [hsl]) hst
      rw [hU]
      obtain ⟨-, s', -, -, hgs', hsl', hst', hst''⟩ := block_U_entryG ρ roleOf tagTr Φ σ' Pt Pg Fam trXL crd lix hinj
        hFc hcomm TC hlineTup hPgA htotL w hAio (p 0) _ o i (by rw [hU]; exact hB)
      have hstr := hst'.symm.trans hst
      obtain rfl := htotL _ s' s (by rw [hsl', hsl]) (hgs'.trans (TC.grade _ s hP).symm) (ofFn_crd_inj ρ crd hstr)
      rw [blockGate_one ρ roleOf tagTr lineR Φ σ' Pt Pg Fam trXL κ crd lix par TC hRd w t refs (p 0) s' hP
        (by rw [hsl']) _ _ hst'' hst', map_one, one_mul]
  fit refs _ t p q hlaw o i hne := by
    rw [tagKeyBlocksP_block] at hne
    exact block_fitU ρ roleOf tagTr lineR Φ σ' Pt Pg Fam trXL crd lix hinj hFc hcomm TC hlineTup hL hPgA w refs t p q
      hlaw o i hne
  law refs h := plain_lawP ρ roleOf tagTr lineR Φ σ' Pt Pg Fam hinj (.block w) rfl hΨ hFc
    (block_hio ρ roleOf tagTr lineR Φ σ' Pt Pg Fam trXL crd lix hinj hFc hcomm TC hlineTup hL
      (pg_supp_of_eq ρ tagTr Φ σ' Pt Pg trXL TC hPgA) w) refs h

/-- **The conditions of the plain role atoms from the tags of the coordinates, the collected blocks keyed on the strand
lists accepted by their gates** (Lemma 17.27): as `plainCondsL_of_tags`, when the output `A` of a nonzero entry of
the block of a collected block at a tag carries the strands of its input (`hAio`), the first strand of `A` with the
left label keeps a coordinate on the projector of a tag (`hAstr0`) and the unions of the collected blocks are keyed
at the carrier on the strand lists accepted by the gates (`hkey`). -/
theorem plainCondsL_of_tagsG [Fintype G] (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
    (σc : Lp.K →+* Lp.K) (par : Fin sd → ZMod 2) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (hCI : CoefInclusion ρ roleOf Φ (someL σ') κ Pt Pg Fam) (hL : LineDims ρ lineR Φ (someL σ'))
    (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (hlineTup : ∀ (ℓ : LineLetter N) (s : Fin (pdim Φ (someL σ') (ρ.letter (CompiledLetter.ofLine ℓ))))
      (j : Fin (sOf ρ (ρ.letter (CompiledLetter.ofLine ℓ)))),
      tupT Φ (someL σ') (sOf ρ) tup _ s j = if j.val = 0 then (lix ℓ).1 else (lix ℓ).2)
    (hRd : ∀ (z : List (Fin d)) (t : ℕ), readerKron Φ (someL σ') (ρ.letter .even)
      (readerFam Φ (someL σ') (Fam z) (ρ.letter .even) t) = Pt (ρ.letter .even) (z.getD t 0))
    (hPgA : ∀ v, Pg (ρ.letter .even) v = Pt (ρ.letter .even) v)
    (hPtD : ∀ (v v' : Fin d) (s : Fin (pdim Φ (someL σ') (ρ.letter .even))),
      Pt (ρ.letter .even) v s s ≠ 0 → Pt (ρ.letter .even) v' s s ≠ 0 → v = v')
    (hAstr0 : ∀ (v : Fin d) (s s' : Fin (pdim Φ (someL σ') (ρ.letter .even))), Pt (ρ.letter .even) v s s ≠ 0 →
      (coordLabels Φ (someL σ') _ s).1 = (coordLabels Φ (someL σ') _ s').1 →
      tupT Φ (someL σ') (sOf ρ) tup _ s ⟨0, by rw [sOf_even]; omega⟩ =
        tupT Φ (someL σ') (sOf ρ) tup _ s' ⟨0, by rw [sOf_even]; omega⟩ → Pt (ρ.letter .even) v s' s' ≠ 0)
    (hcomm : ∀ (z : List (Fin d)) (w : W),
      FamComm ρ Φ (someL σ') (ptAt Φ (someL σ') Pg z) (Fam z) (.block w))
    (hAio : ∀ (w : W) (v : Fin d) (l c : J₀)
      (o : WordIdx (pdim Φ (someL σ'))
        ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block w)))))
      (i : WordIdx (pdim Φ (someL σ'))
        ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block w))))),
      couponBlk ρ roleOf Φ σ' Pt Pg Fam (ρ.coupon (.block w)) [v] l c o i ≠ 0 →
        (tupStrands crd Fr tup o).drop (2 * (ρ.words w).length) = tupStrands crd Fr tup i)
    (hkey : ∀ (w : W) (refs : TagRefs) (t : Fin kt → Fin d) (l : J₀),
      KeyedOn (· = 1) (blockPos crd (2 * (ρ.words w).length))
        (fun o i => (PK).block (ρ.coupon (.block w)) l (tagTr (refConfig (List.ofFn t, List.ofFn t) refs).1) o i)
        (fun o => tupStrands crd Fr tup o) (fun i => tupStrands crd Fr tup i)
        (fun ys xs => blockGate ρ lineR crd (keyFrRL tagTr (trXv tagTr trXL) κ crd PK Fr tup)
          (keyPlainML κ crd par PK Fr tup) (keyCL crd PK) w t refs l ys xs ≠ 0))
    (hidx : ∀ (k : CompiledRole N W) (refs : TagRefs), isPlain k = true →
      (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S → ∀ i, idx (Fin.castAdd T.letters (ρ.coupon k), refs) i < kt) :
    PlainCondsL ρ roleOf tagTr lineR trXL crd (keyFrL κ crd par PK Fr tup)
      (keyFrRL tagTr (trXv tagTr trXL) κ crd PK Fr tup) frSh (keyPlainML κ crd par PK Fr tup) σc par (κ := κ) (e := e)
      S kt Fr legs idx Ψ (keyCL crd PK) := by
  refine plainCondsL_of_keys ρ roleOf tagTr lineR trXL κ crd frSh σc par S kt Fr tup legs idx Ψ hinj hB htotL hsp PK
    hidx (fun ℓ l => ?_)
    (fun ℓ ℓ' => swap_keysT ρ roleOf tagTr lineR Φ σ' Pt Pg Fam trXL κ crd lix hinj hΨ hFc hCI hL TC hlineTup ℓ ℓ')
    (fun w => block_keysG ρ roleOf tagTr lineR Φ σ' Pt Pg Fam trXL κ crd lix par hinj hΨ hFc hCI hL TC hlineTup hRd
      hPgA hPtD htotL hAstr0 hcomm w (hAio w) (hkey w))
    (fun w l g o i hne ι' heq => ?_) (fun w l g o i hne ι heq => ?_)
  · refine ⟨1, fun j => if j.val = 0 then (lix ℓ).1 else (lix ℓ).2, ?_, rfl⟩
    rw [hsp]
    have hc := hL ℓ l (lineR ℓ l)
    rw [ite_eq_left rfl] at hc
    obtain ⟨i⟩ : Nonempty (Φ.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ)))) l (lineR ℓ l)) :=
      Fintype.card_pos_iff.mp (by omega)
    refine ⟨i, ?_, ?_⟩
    · have h := TC.lineGrade ℓ (totEquiv Φ (someL σ') _ ⟨(l, lineR ℓ l), i⟩)
      unfold grT at h
      rwa [Equiv.symm_apply_apply] at h
    · funext j
      have h := hlineTup ℓ (totEquiv Φ (someL σ') _ ⟨(l, lineR ℓ l), i⟩) j
      unfold tupT at h
      rwa [Equiv.symm_apply_apply] at h
  · rw [tagKeyBlocksP_block] at hne
    obtain ⟨-, s', -, -, hg', hl', -, hst'⟩ := block_U_entryG ρ roleOf tagTr Φ σ' Pt Pg Fam trXL crd lix hinj hFc
      hcomm TC hlineTup hPgA htotL w (hAio w) l g o i hne
    rw [hst', blockCodes_lix, digits_trCoord] at heq
    have ht : tupT Φ (someL σ') (sOf ρ) tup _ s' = ι' := by
      funext j
      have h := congrFun (List.ofFn_injective (List.append_cancel_left heq)) j
      exact (Prod.mk.inj (crd.injective h)).2
    have key := tupleSp_of_coordLabels Φ σ' (sOf ρ) Fr.gr tup s' hl'
    rw [hg', ht] at key
    rw [hsp]
    exact key
  · rw [tagKeyBlocksP_block] at hne
    obtain ⟨-, s, -, -, hg, hl, hst, -⟩ := block_U_entryG ρ roleOf tagTr Φ σ' Pt Pg Fam trXL crd lix hinj hFc
      hcomm TC hlineTup hPgA htotL w (hAio w) l g o i hne
    rw [hst, digits_trCoord] at heq
    have ht : tupT Φ (someL σ') (sOf ρ) tup _ s = ι := by
      funext j
      have h := congrFun (List.ofFn_injective heq) j
      exact (Prod.mk.inj (crd.injective h)).2
    have key := tupleSp_of_coordLabels Φ σ' (sOf ρ) Fr.gr tup s hl
    rw [hg, ht] at key
    rw [hsp]
    exact key

end PlainBlocks

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
