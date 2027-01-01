module

public import SymPlGH.Paper.Section14PlusDiscTextReads
public import SymPlGH.Even.Direct.Route.RouteTextKinds

/-!
# Keyed variables at the legs have the same kind (Lemma 14.36)

The kind of a variable of a compressed expression (`CExpr.varKinds`) is the kind of its variable leaf
(`varKinds_eq_map_plusVarLeaves`): none at a local tensor, the letter at a reader and at a selection of one letter. So
the kind index of the label at the coordinate of a variable is read off its variable leaf (`kindIdx_get_vars`). Two
keyed texts whose legs agree at the local tensors with words give their variables with the same key at a leg or at a
local tensor the same kind index (`kindIdx_eq_of_keyVarMap`): the key fixes the letter of the leg through the words of
the local tensor, and the piece on the leg has at most one variable.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S : CouponSignature n}

/-- **The kind of a variable leaf**: none at a local tensor, the letter at a reader and at a selection. -/
def leafVarKind : CExpr S → Option (Fin n)
  | .read a => some a
  | .select (a :: _) => some a
  | _ => none

/-- **The kinds of the variables are those of the variable leaves.** -/
theorem varKinds_eq_map_plusVarLeaves : ∀ c : CExpr S, CExpr.varKinds c = (plusVarLeaves c).map leafVarKind
  | .occ _ => rfl
  | .read _ => rfl
  | .select ls => by simp [CExpr.varKinds, plusVarLeaves, leafVarKind]
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp f g => by
      simp [CExpr.varKinds, plusVarLeaves, varKinds_eq_map_plusVarLeaves f, varKinds_eq_map_plusVarLeaves g]
  | .tensor f g => by
      simp [CExpr.varKinds, plusVarLeaves, varKinds_eq_map_plusVarLeaves f, varKinds_eq_map_plusVarLeaves g]

/-- **The kind index at the coordinate of a variable is the kind of its variable leaf.** -/
theorem kindIdx_get_vars (X : CompressedExpansion S) (ws : WordProgram) {c : CExpr S}
    {E : Σ u v, OExpr S u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps)) {m : ℕ} {p : ℕ}
    {x : CExpr S} (hp : ps[m]? = some p) (hx : (plusVarLeaves c)[m]? = some x) :
    (Expr.kindIdx E.2.2)[p]? = some (kindCode (leafVarKind x)) := by
  have h := kindIdx_vars X ws c hE
  rw [varKinds_eq_map_plusVarLeaves] at h
  have hk : ((plusVarLeaves c).map leafVarKind)[m]? = some (leafVarKind x) := by simp [hx]
  obtain ⟨k', p', hk', hp', hr⟩ : ∃ k' p', ((plusVarLeaves c).map leafVarKind)[m]? = some k' ∧ ps[m]? = some p' ∧
      (Expr.kindIdx E.2.2)[p']? = some (kindCode k') := by
    have hlt : m < ps.length := (List.getElem?_eq_some_iff.mp hp).1
    have hlen := h.length_eq
    have hlt' : m < ((plusVarLeaves c).map leafVarKind).length := by omega
    exact ⟨_, _, List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem hlt, List.forall₂_iff_get.mp h |>.2 m hlt' hlt⟩
  rw [hk] at hk'
  rw [hp] at hp'
  cases hk'
  cases hp'
  exact hr

end Generic

/-! ## Keyed variables -/

/-- **A key at a leg or at a local tensor.** -/
def PlusVarKey.AtLeg : PlusVarKey → Prop
  | .leg _ _ _ _ => True
  | .occ _ _ => True
  | _ => False

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **Variables with the same key at a leg or at a local tensor have the same kind index**, in two keyed closed texts
whose legs agree at the local tensors with words, the piece on a leg having at most one variable. -/
theorem kindIdx_eq_of_keyVarMap {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    {wsT wsD : WordProgram} {cT cD : CExpr P.R.signature} {ET ED : Σ u v, OExpr P.R.signature u v}
    {psT psD : List ℕ} {keysT keysD : List PlusVarKey}
    (hET : CExpr.expandVars P.X wsT cT = some (ET, psT)) (hED : CExpr.expandVars P.X wsD cD = some (ED, psD))
    (hkT : Keyed Cat K r legT cT keysT) (hkD : Keyed Cat K r legD cD keysD)
    (hleg : ∀ i j u v, Record.legWords Cat K r i j = some (u, v) → ∀ o a, legT i j o a = legD i j o a)
    (hone : ∀ i j o a x y, x ∈ plusVarLeaves (legD i j o a) → y ∈ plusVarLeaves (legD i j o a) → x = y)
    {v : Fin psD.length} {v' : Fin psT.length} (hv : keyVarMap (psT := psT) keysT keysD v = some v')
    (hkey : ∀ key, keysD[v.val]? = some key → key.AtLeg) :
    (Expr.kindIdx ED.2.2)[psD.get v]? = (Expr.kindIdx ET.2.2)[psT.get v']? := by
  unfold keyVarMap at hv
  cases hk : keysD[v.val]? with
  | none => rw [hk] at hv; cases hv
  | some key =>
      rw [hk] at hv
      simp only at hv
      split_ifs at hv with hlt
      cases hv
      have hlenT : psT.length = keysT.length := by
        rw [plusVarCount_expandVars P.X wsT cT hET, ← length_plusVarLeaves, hkT.1]
      have hlenD : psD.length = keysD.length := by
        rw [plusVarCount_expandVars P.X wsD cD hED, ← length_plusVarLeaves, hkD.1]
      have hkT' : keysT[keysT.idxOf key]? = some key := by
        have hl : keysT.idxOf key < keysT.length := hlenT ▸ hlt
        rw [List.getElem?_eq_getElem hl, List.getElem_idxOf hl]
      obtain ⟨xD, hxD⟩ : ∃ x, (plusVarLeaves cD)[v.val]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by rw [hkD.1, ← hlenD]; exact v.isLt)⟩
      obtain ⟨xT, hxT⟩ : ∃ x, (plusVarLeaves cT)[keysT.idxOf key]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by rw [hkT.1, ← hlenT]; exact hlt)⟩
      have hlD := hkD.2 v.val key xD hk hxD
      have hlT := hkT.2 (keysT.idxOf key) key xT hkT' hxT
      rw [List.get_eq_getElem, List.get_eq_getElem,
        kindIdx_get_vars P.X wsD hED (List.getElem?_eq_getElem v.isLt) hxD,
        kindIdx_get_vars P.X wsT hET (List.getElem?_eq_getElem hlt) hxT]
      have hat := hkey key hk
      cases key with
      | leg i j o t =>
          obtain ⟨u, w, a, hw, ha, hx⟩ := hlD
          obtain ⟨u', w', a', hw', ha', hx'⟩ := hlT
          rw [hw] at hw'
          cases hw'
          rw [ha] at ha'
          cases ha'
          rw [hleg i j u w hw o a] at hx'
          rw [hone i j o a xD xT hx hx']
      | occ i j =>
          obtain ⟨k, rfl⟩ := hlD
          obtain ⟨k', rfl⟩ := hlT
          rfl
      | trans _ _ _ => exact absurd hat id
      | transport _ => exact absurd hat id
      | rot _ _ _ => exact absurd hat id


/-! ## The legs of the expansion and of the discs -/

variable (Cat K r)

/-- **At a local tensor with words the legs of the expansion are the legs of the discs.** -/
theorem runLeg_eq_discLeg {i j : ℕ} {u v : Word} (h : Record.legWords Cat K r i j = some (u, v)) (o : ℕ)
    (a : Letter) :
    Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i j o a =
      Record.discLeg Cat K r i j o a := by
  unfold Record.discLeg PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  rw [discStarts_of_legWords Cat K h o]

/-- **The piece on a leg of the discs has at most one variable.** -/
theorem discLeg_leaves_subsingleton (i j o : ℕ) (a : Letter) (x y : CExpr P.R.signature)
    (hx : x ∈ plusVarLeaves (Record.discLeg Cat K r i j o a))
    (hy : y ∈ plusVarLeaves (Record.discLeg Cat K r i j o a)) : x = y := by
  rcases mem_plusVarLeaves_stdLegS Cat hx with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ <;>
    rcases mem_plusVarLeaves_stdLegS Cat hy with ⟨h1', rfl⟩ | ⟨h1', h2', rfl⟩
  · rfl
  · rw [h1] at h1'; cases h1'
  · rw [h1] at h1'; cases h1'
  · rfl

end SymPlGH.Paper.Section14Record
