module

public import SymPlGH.Decision.Even.Costate

@[expose] public section

attribute [local simp] Function.swap

/-!
# The entrance roles of an even certificate and their laws

Theorem 42.1, test 1 (`H_{xy}² = β_x β_y K_{I(x),J(y)}`), with Lemmas 14.13 and 14.20. The third
further identity of a shape carries the number of its
**entrance roles** (`EntRoles`): the slot `Z` of `ζ`, the gauges of the two shores, the strings of both shores
(for every grade `1 ≤ j ≤ N` a word with its class vectors and their transposes) and the edge coupon with its
constant and the inverse of the constant. With the cyclic datum of the certificate, the identities of the
entrance (`entIds`) are the further identities that the even checks require (`entOf`); when the roles are ill
formed (`entOK` fails) or there is no cyclic datum, `entOf` requires an identity that does not evaluate. At
matrices of the augmented shape with its literals they give the laws of the entrance (`EntLaws`,
`entLaws_of`): `Z` is the root of unity of the datum and `H` its replica, the gauges are roots of unity of
order dividing `N` (the layout's `N`, which is the full period `h` of the datum; Theorem 42.1 tests
`β^{h/2} = 1`, which implies this), the class vectors satisfy the costate law of the own passage, and the edge coupon gives
`e · H_{xy}²` with `e` invertible.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Record.Direct Finset

/-- A string: `(word, class vector slot V (dim × q), transposed slot Vᵀ (q × dim))`. -/
abbrev EntString := List (ℕ × Bool) × ℕ × ℕ

/-- **The entrance roles**: `(Z, (γ_L, γ_R), (strings of L, strings of R), (E, e, e⁻¹))`; the string of
grade `j` of a shore is the entry `j - 1` of its list. -/
abbrev EntRoles := ℕ × (ℕ × ℕ) × (List EntString × List EntString) × (ℕ × ℕ × ℕ)

namespace EntRoles
variable (E : EntRoles)
/-- The zero slot of the entrance roles. -/
def zslot : ℕ := E.1
/-- The gauge slot of a shore (`true` the shore R). -/
def gauge (sh : Bool) : ℕ := if sh then E.2.1.2 else E.2.1.1
/-- The strings of a shore. -/
def strings (sh : Bool) : List EntString := if sh then E.2.2.1.2 else E.2.2.1.1
/-- The string of a shore and a grade. -/
def str (sh : Bool) (j : ℕ) : EntString := (E.strings sh).getD (j - 1) default
/-- The edge slot of the entrance roles. -/
def edge : ℕ := E.2.2.2.1
/-- The edge constant slot of the entrance roles. -/
def econst : ℕ := E.2.2.2.2.1
/-- The edge inverse slot of the entrance roles. -/
def einv : ℕ := E.2.2.2.2.2
end EntRoles

/-- The number carried by the third further identity of a shape. -/
def header3 (s : Shape) : ℕ :=
  match s.extra.getD 2 ([], []) with
  | (t :: _, _) => t.2.2
  | _ => 0

/-- **The entrance roles read from a shape.** -/
def entRolesOf (s : Shape) : EntRoles := (Encodable.decode (α := EntRoles) (header3 s)).getD default

variable (s : Shape) (lay : EvenLayout) (R : EvenRoles) (E : EntRoles)

/-- The dimension of the word of a string. -/
def strDim (S : EntString) : ℕ := (dimsOf R.dim S.1).prod

/-- The identities of a string of a shore: the matched identities of every costate and the transpose
identities. -/
def strIds (sh : Bool) (S : EntString) : List (List MTok × List MTok) :=
  ((List.range lay.P).flatMap fun i => Costate.costateIds lay.P (uq s lay) (lettersOf R.dim (R.slot sh) S.1) S.2.2 i) ++
    transIds (strDim R S) lay.P (uq s lay) (R.unitSlots (strDim R S)) S.2.1 S.2.2

/-- **The identities of the entrance** at the cyclic datum `(t, n, cExp)`. -/
def entIds (t n : ℕ) (cExp : List (List ℕ)) : List (List MTok × List MTok) :=
  zetaIds t n lay.P R.hslot E.zslot cExp (uq s lay) ++
  gaugeIds lay.P lay.N (uq s lay) (E.gauge false) ++ gaugeIds lay.P lay.N (uq s lay) (E.gauge true) ++
  (E.strings false).flatMap (strIds s lay R false) ++ (E.strings true).flatMap (strIds s lay R true) ++
  edgeIds lay.P (uq s lay) (E.gauge false) (E.gauge true) (E.str true 1).2.2 (E.str false 1).2.2 E.edge E.econst
    E.einv R.hslot

/-- The strings of a shore are well formed: one per grade `1 ≤ j ≤ N` with `N = h` the full period of the cyclic
datum (the layout's `N`, the replica degree minus two), words of table letters, slots of their sizes,
literal unit columns of their dimensions. -/
def strOK (sh : Bool) : Bool :=
  decide ((E.strings sh).length = lay.N) &&
  (E.strings sh).all fun S => S.1.all (fun a => decide (a.1 < R.letters.length)) &&
    slotSizeB s S.2.1 (strDim R S) lay.P && slotSizeB s S.2.2 lay.P (strDim R S) &&
    (List.range (strDim R S)).all fun a => unitSlotB s (R.unitSlots (strDim R S) a) (strDim R S) a

/-- **The entrance roles are well formed.** -/
def entOK : Bool :=
  rolesOK s lay R && decide (0 < lay.N) && slotSizeB s E.zslot 1 1 &&
  slotSizeB s (E.gauge false) lay.P 1 && slotSizeB s (E.gauge true) lay.P 1 &&
  strOK s lay R E false && strOK s lay R E true &&
  slotSizeB s E.edge (strDim R (E.str true 1) * strDim R (E.str false 1)) 1 &&
  slotSizeB s E.econst 1 1 && slotSizeB s E.einv 1 1

/-- **The identities of the entrance required of an even certificate** (Theorem 42.1, test 1). -/
def entOf (_c : SheetCode) (cc : Option CycCode) (s : Shape) (lay : EvenLayout) : Ids :=
  cc.elim [badId] fun d =>
    if entOK s lay (rolesOf s) (entRolesOf s) then entIds s lay (rolesOf s) (entRolesOf s) d.1 d.2.2.1 d.2.2.2.1
    else [badId]

variable (A : ℕ → FM)

/-- **The laws of the entrance** (Theorem 42.1, test 1; Lemmas 14.20 and 14.13). -/
structure EntLaws (t n : ℕ) (cExp : List (List ℕ)) : Prop where
  zeta : ZetaLaws t n lay.P cExp ((evenAug s lay).mat A E.zslot 0 0) ((evenAug s lay).mat A R.hslot)
  npos : 0 < lay.N
  len : ∀ sh, (E.strings sh).length = lay.N
  gauge : ∀ sh, ∀ x < lay.P, (evenAug s lay).mat A (E.gauge sh) x 0 ^ lay.N = 1
  matched : ∀ sh, ∀ S ∈ E.strings sh, ∀ i < lay.P, ∀ k < lay.P, ∀ y', Valid R.dim S.1 y' →
    sumOver R.dim S.1 (fun y => (evenAug s lay).mat A S.2.1 (flatOf (dimsOf R.dim S.1) y) i *
      wordBlock lay.P (passR s lay A R sh) S.1 k i y y') =
    if k = i then (evenAug s lay).mat A S.2.1 (flatOf (dimsOf R.dim S.1) y') i else 0
  einv : (evenAug s lay).mat A E.econst 0 0 * (evenAug s lay).mat A E.einv 0 0 = 1
  edge : ∀ x < lay.P, ∀ y < lay.P,
    (evenAug s lay).mat A (E.gauge false) x 0 * (evenAug s lay).mat A (E.gauge true) y 0 *
      ∑ a ∈ range (strDim R (E.str true 1)), ∑ b ∈ range (strDim R (E.str false 1)),
        (evenAug s lay).mat A (E.str true 1).2.1 a y * (evenAug s lay).mat A (E.str false 1).2.1 b x *
          (evenAug s lay).mat A E.edge (a * strDim R (E.str false 1) + b) 0 =
      (evenAug s lay).mat A E.econst 0 0 * (evenAug s lay).mat A R.hslot x y ^ 2

variable {s lay R E A}

/-- The passage slots of the letters of a word of table letters have the sizes of their letters. -/
theorem slotSizes_of_rolesOK (hok : rolesOK s lay R = true) {W : List (ℕ × Bool)}
    (hW : ∀ a ∈ W, a.1 < R.letters.length) (sh : Bool) :
    ∀ a ∈ W, (evenAug s lay).rows (R.slot sh a) = R.dim a.1 * lay.P ∧
      (evenAug s lay).cols (R.slot sh a) = lay.P * R.dim a.1 := by
  simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨-, hlet⟩, -⟩, -⟩, -⟩, -⟩ := hok
  intro a ha
  have hx := hW a ha
  have he := List.getElem_mem hx
  have hxe := letter_eq (R := R) hx
  have hd : R.dim a.1 = (R.letters[a.1]).1 := by simp [EvenRoles.dim, hxe]
  rw [hd]
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, -⟩, -⟩ := hlet _ he
  obtain ⟨an, ab⟩ := a
  cases sh <;> cases ab <;> simp only [EvenRoles.slot, hxe]
  exacts [slotSize_aug h1, slotSize_aug h2, slotSize_aug h3, slotSize_aug h4]

/-- When `N` is positive, the string of grade `1` is among the listed strings. -/
theorem str_mem {sh : Bool} (hlen : (E.strings sh).length = lay.N) (hN : 0 < lay.N) :
    E.str sh 1 ∈ E.strings sh := by
  simp only [EntRoles.str, Nat.sub_self]
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

/-- **The laws of the entrance from its identities.** -/
theorem entLaws_of {L : List ℝ} (hl : (evenAug s lay).Lits L A) (hok : entOK s lay R E = true) {t n : ℕ}
    {cExp : List (List ℕ)}
    (h : ∀ e ∈ entIds s lay R E t n cExp, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e) :
    EntLaws s lay R E A t n cExp := by
  have hok' := hok
  simp only [entOK, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hR, hN⟩, hZ⟩, hgL⟩, hgR⟩, hsL⟩, hsR⟩, hE⟩, hC⟩, hCi⟩ := hok'
  have hR' := hR
  simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR'
  obtain ⟨⟨⟨⟨⟨hP, -⟩, hH⟩, -⟩, -⟩, -⟩ := hR'
  have hu := fun a (ha : a < lay.P) => uq_unit (s := s) hl ha
  have hstr : ∀ sh, strOK s lay R E sh = true → (E.strings sh).length = lay.N ∧ ∀ S ∈ E.strings sh,
      (∀ a ∈ S.1, a.1 < R.letters.length) ∧
      ((evenAug s lay).rows S.2.1 = strDim R S ∧ (evenAug s lay).cols S.2.1 = lay.P) ∧
      ((evenAug s lay).rows S.2.2 = lay.P ∧ (evenAug s lay).cols S.2.2 = strDim R S) ∧
      ∀ a < strDim R S, (evenAug s lay).rows (R.unitSlots (strDim R S) a) = strDim R S ∧
        (evenAug s lay).cols (R.unitSlots (strDim R S) a) = 1 ∧
        (evenAug s lay).mat A (R.unitSlots (strDim R S) a) = unitCol (strDim R S) a := by
    intro sh hs
    simp only [strOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
    refine ⟨hs.1, fun S hS => ?_⟩
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs.2 S hS
    exact ⟨h1, slotSize_aug h2, slotSize_aug h3, fun a ha => unitSlot_aug hl (h4 a (List.mem_range.2 ha))⟩
  have hsh : ∀ sh, strOK s lay R E sh = true := fun sh => by cases sh <;> assumption
  have mem : ∀ e, e ∈ zetaIds t n lay.P R.hslot E.zslot cExp (uq s lay) ∨
      e ∈ gaugeIds lay.P lay.N (uq s lay) (E.gauge false) ∨ e ∈ gaugeIds lay.P lay.N (uq s lay) (E.gauge true) ∨
      e ∈ (E.strings false).flatMap (strIds s lay R false) ∨ e ∈ (E.strings true).flatMap (strIds s lay R true) ∨
      e ∈ edgeIds lay.P (uq s lay) (E.gauge false) (E.gauge true) (E.str true 1).2.2 (E.str false 1).2.2 E.edge
        E.econst E.einv R.hslot → PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e := by
    intro e he
    refine h e ?_
    simp only [entIds, List.mem_append]
    rcases he with he | he | he | he | he | he
    exacts [Or.inl (Or.inl (Or.inl (Or.inl (Or.inl he)))), Or.inl (Or.inl (Or.inl (Or.inl (Or.inr he)))),
      Or.inl (Or.inl (Or.inl (Or.inr he))), Or.inl (Or.inl (Or.inr he)), Or.inl (Or.inr he), Or.inr he]
  have strMem : ∀ sh, ∀ S ∈ E.strings sh, ∀ e ∈ strIds s lay R sh S,
      PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e := by
    intro sh S hS e he
    cases sh
    · exact mem e (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_flatMap.2 ⟨S, hS, he⟩)))))
    · exact mem e (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_flatMap.2 ⟨S, hS, he⟩))))))
  have trans : ∀ sh, ∀ S ∈ E.strings sh, ∀ a < strDim R S, ∀ i < lay.P,
      (evenAug s lay).mat A S.2.2 i a = (evenAug s lay).mat A S.2.1 a i := by
    intro sh S hS
    obtain ⟨-, hV, hVT, hw⟩ := (hstr sh (hsh sh)).2 S hS
    exact trans_of_ids hu hw hV hVT fun e he => strMem sh S hS e (List.mem_append_right _ he)
  have hlenL := (hstr false hsL).1
  have hlenR := (hstr true hsR).1
  have mR := str_mem hlenR hN
  have mL := str_mem hlenL hN
  obtain ⟨-, -, hVTR, -⟩ := (hstr true hsR).2 _ mR
  obtain ⟨-, -, hVTL, -⟩ := (hstr false hsL).2 _ mL
  have hedge := edge_of_ids hu (slotSize_aug hgL) (slotSize_aug hgR) hVTR hVTL (slotSize_aug hE) (slotSize_aug hC)
    (slotSize_aug hCi) (slotSize_aug hH) fun e he => mem e (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he)))))
  refine ⟨zeta_of_ids hu (slotSize_aug hH) (slotSize_aug hZ) fun e he => mem e (Or.inl he), hN,
    fun sh => (hstr sh (hsh sh)).1, fun sh => ?_, fun sh S hS i hi => ?_, hedge.1, fun x hx y hy => ?_⟩
  · cases sh
    · exact gauge_of_ids hu (slotSize_aug hgL) fun e he => mem e (Or.inr (Or.inl he))
    · exact gauge_of_ids hu (slotSize_aug hgR) fun e he => mem e (Or.inr (Or.inr (Or.inl he)))
  · obtain ⟨hW, -, hVT, -⟩ := (hstr sh (hsh sh)).2 S hS
    exact (Costate.costate_iff hP hu R.dim (R.slot sh) S.1 (slotSizes_of_rolesOK hR hW sh) hi hVT
      (V := S.2.1) (fun a ha => trans sh S hS a ha i hi)).mp
      fun e he => strMem sh S hS e (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, he⟩))
  · rw [← hedge.2 x hx y hy]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [trans true _ mR a (Finset.mem_range.1 ha) y hy, trans false _ mL b (Finset.mem_range.1 hb) x hx]

/-- **The laws of the entrance at a passing certificate**: at matrices of the augmented shape with its literals
and further identities, the even checks with identities containing `entOf` give the laws of the entrance at
the cyclic datum of the certificate. -/
theorem entLaws_of_extra {more : MoreIds} (hmore : ∀ c cc s lay, ∀ e ∈ entOf c cc s lay, e ∈ more c cc s lay)
    {c : SheetCode} {d : CycCode} {L : List ℝ}
    (hv : evenValid more c (some d) s = true) (hl : (evenAug s (layOf s)).Lits L A)
    (hex : (evenAug s (layOf s)).Extra A) :
    EntLaws s (layOf s) (rolesOf s) (entRolesOf s) A d.1 d.2.2.1 d.2.2.2.1 := by
  have hm := evenValid_more hv
  have hx : ∀ e ∈ s.extra, PairAt ((evenAug s (layOf s)).mat A) (evenAug s (layOf s)).rows
      (evenAug s (layOf s)).cols e := fun e he =>
    hex e (by rw [evenAug_extra]; exact List.mem_append_left _ (List.mem_append_left _ he))
  by_cases hok : entOK s (layOf s) (rolesOf s) (entRolesOf s) = true
  · refine entLaws_of hl hok fun e he => hx e (hm e (hmore _ _ _ _ e ?_))
    simp only [entOf, Option.elim, hok, ↓reduceIte]
    exact he
  · exfalso
    have hb : badId ∈ s.extra := hm badId (hmore _ _ _ _ _ (by simp [entOf, hok]))
    obtain ⟨r, c', F, G, h1, -⟩ := hx badId hb
    simp [badId, mres, mstep] at h1

end SymPlGH.Decision.Even.Cert
