module

public import SymPlGH.Decision.Even.Exist.CertFrame

/-!
# Reading the frame of an even certificate

See Section 42 and Theorems 42.1 and 42.2. At the shape of the parts of a frame (with any further
identities after the headers) the headers decode to the roles of the frame (`rolesOf_eq`, …, `nRolesOf_eq`); every
named slot lies in the matrix list with the size and the literal entries of its name (`rows_pos`, `cols_pos`,
`mats_getD_pos`), and at every assignment agreeing with the slots on the old slots its matrix is the matrix of its
name cut to its size (`aug_pos`). The roles of the frame point to the slots of their names (`roles_slot`,
`roles_unitSlots`, `ent_str`, `cpn_jn`, `bank_cur`, `pRoles_rem`, `cupSlot_eq`, `nRoles_path`, …), and the integer
data of the shape are those of the frame (`dims_shape`, `nrem_shape`, `dimC_shape`, `eblk_shape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Record.Direct

namespace CertFrame

variable (F : CertFrame) (ex : List (List MTok × List MTok))

/-! ### The headers -/

/-- The second header of the frame shape encodes the letter roles. -/
theorem header2_eq : header2 (F.parts.shapeWith (F.parts.heads ++ ex)) = Encodable.encode F.roles := rfl
/-- The third header of the frame shape encodes the entrance roles. -/
theorem header3_eq : header3 (F.parts.shapeWith (F.parts.heads ++ ex)) = Encodable.encode F.entRoles := rfl
/-- The fourth header of the frame shape encodes the coupon roles. -/
theorem header4_eq : header4 (F.parts.shapeWith (F.parts.heads ++ ex)) = Encodable.encode F.cpnRoles := rfl
/-- The fifth header of the frame shape encodes the bank roles. -/
theorem header5_eq : header5 (F.parts.shapeWith (F.parts.heads ++ ex)) = Encodable.encode F.bankRoles := rfl
/-- The sixth header of the frame shape encodes the unit decoder roles. -/
theorem header6_eq : header6 (F.parts.shapeWith (F.parts.heads ++ ex)) = Encodable.encode udecRoles := rfl
/-- The seventh header of the frame shape encodes the piece roles. -/
theorem header7_eq : header7 (F.parts.shapeWith (F.parts.heads ++ ex)) = Encodable.encode F.pRoles := rfl
/-- The eighth header of the frame shape encodes the cup roles. -/
theorem header8_eq : header8 (F.parts.shapeWith (F.parts.heads ++ ex)) = Encodable.encode F.gRoles := rfl
/-- The ninth header of the frame shape encodes the normal form roles. -/
theorem header9_eq : header9 (F.parts.shapeWith (F.parts.heads ++ ex)) = Encodable.encode F.nRoles := rfl

/-- The letter roles read from the frame shape are the frame roles. -/
theorem rolesOf_eq : rolesOf (F.parts.shapeWith (F.parts.heads ++ ex)) = F.roles := by
  rw [rolesOf, header2_eq, Encodable.encodek]; rfl

/-- The entrance roles read from the frame shape are the frame entrance roles. -/
theorem entRolesOf_eq : entRolesOf (F.parts.shapeWith (F.parts.heads ++ ex)) = F.entRoles := by
  rw [entRolesOf, header3_eq, Encodable.encodek]; rfl

/-- The coupon roles read from the frame shape are the frame coupon roles. -/
theorem cpnRolesOf_eq : cpnRolesOf (F.parts.shapeWith (F.parts.heads ++ ex)) = F.cpnRoles := by
  rw [cpnRolesOf, header4_eq, Encodable.encodek]; rfl

/-- The bank roles read from the frame shape are the frame bank roles. -/
theorem bankRolesOf_eq : bankRolesOf (F.parts.shapeWith (F.parts.heads ++ ex)) = F.bankRoles := by
  rw [bankRolesOf, header5_eq, Encodable.encodek]; rfl

/-- The unit decoder roles read from the frame shape are the unit decoder roles. -/
theorem udecRolesOf_eq : udecRolesOf (F.parts.shapeWith (F.parts.heads ++ ex)) = udecRoles := by
  rw [udecRolesOf, header6_eq, Encodable.encodek]; rfl

/-- The piece roles read from the frame shape are the frame piece roles. -/
theorem pRolesOf_eq : pRolesOf (F.parts.shapeWith (F.parts.heads ++ ex)) = F.pRoles := by
  rw [pRolesOf, header7_eq, Encodable.encodek]; rfl

/-- The cup roles read from the frame shape are the frame cup roles. -/
theorem gRolesOf_eq : gRolesOf (F.parts.shapeWith (F.parts.heads ++ ex)) = F.gRoles := by
  rw [gRolesOf, header8_eq, Encodable.encodek]; rfl

/-- The normal form roles read from the frame shape are the frame normal form roles. -/
theorem nRolesOf_eq : nRolesOf (F.parts.shapeWith (F.parts.heads ++ ex)) = F.nRoles := by
  rw [nRolesOf, header9_eq, Encodable.encodek]; rfl

/-- The frame has eight headers. -/
theorem length_hdr : F.parts.hdr.length = 8 := rfl

/-! ### The named slots -/

/-- The frame has one slot per slot name. -/
theorem length_slots (M : SlotName → FM) : (F.slots M).length = F.slotNames.length := by simp [slots]

/-- The slot at the position of a name has its sizes, literal and full matrix. -/
theorem getD_slots (M : SlotName → FM) {n : SlotName} (h : n ∈ F.slotNames) :
    (F.slots M).getD (F.pos n) default = ⟨(F.szOf n).1, (F.szOf n).2, F.litN n, F.fullM M n⟩ := by
  rw [pos_eq]
  exact slot_getD_map_idxOf _ h

/-- The shape of the parts has one matrix per slot name. -/
theorem length_mats : (F.parts.shapeWith ex).mats.length = F.slotNames.length := by
  rw [length_mats_slot (F.mats_parts' fun _ => 0) ex, length_slots]

/-- The position of every slot name is below the number of matrices of the frame shape. -/
theorem pos_lt {n : SlotName} (h : n ∈ F.slotNames) : F.pos n < (F.parts.shapeWith ex).mats.length := by
  rw [length_mats, pos_eq]; exact slot_idxOf_lt h

/-- The position of every slot name is below the number of matrices of the frame parts. -/
theorem pos_lt' {n : SlotName} (h : n ∈ F.slotNames) : F.pos n < F.parts.mats.length := F.pos_lt [] h

/-- The slot of every slot name has its listed row count. -/
theorem rows_pos {n : SlotName} (h : n ∈ F.slotNames) : (F.parts.shapeWith ex).rows (F.pos n) = (F.szOf n).1 := by
  rw [rows_slot (F.mats_parts' fun _ => 0) ex, F.getD_slots _ h]

/-- The slot of every slot name has its listed column count. -/
theorem cols_pos {n : SlotName} (h : n ∈ F.slotNames) : (F.parts.shapeWith ex).cols (F.pos n) = (F.szOf n).2 := by
  rw [cols_slot (F.mats_parts' fun _ => 0) ex, F.getD_slots _ h]

/-- The slot of every slot name has its listed size and literal entries. -/
theorem mats_getD_pos {n : SlotName} (h : n ∈ F.slotNames) :
    (F.parts.shapeWith ex).mats.getD (F.pos n) (0, 0, none) = ((F.szOf n).1, (F.szOf n).2, F.litN n) := by
  show F.parts.mats.getD _ _ = _
  rw [F.mats_parts' fun _ => 0, slotMats_getD, F.getD_slots _ h]
  rfl

/-- The matrix of the slot of every slot name is the box of its assigned matrix. -/
theorem mat_pos (M : SlotName → FM) {n : SlotName} (h : n ∈ F.slotNames) :
    (F.parts.shapeWith ex).mat (slotA (F.slots M)) (F.pos n) = fbox (F.szOf n).1 (F.szOf n).2 (F.fullM M n) := by
  rw [mat_slot (F.mats_parts' M) ex, F.getD_slots _ h]

/-- An assignment agrees with the slots of an assignment of the names on the old slots. -/
def Agrees (lay : EvenLayout) (M : SlotName → FM) (M' : ℕ → FM) : Prop :=
  ∀ k < F.parts.mats.length, (evenAug (F.parts.shapeWith ex) lay).mat M' k =
    (F.parts.shapeWith ex).mat (slotA (F.slots M)) k

/-- Every slot assignment agrees with its own slot matrices. -/
theorem agrees_self (lay : EvenLayout) (M : SlotName → FM) : F.Agrees ex lay M (slotA (F.slots M)) :=
  fun _ hk => evenAug_mat_old _ lay _ hk

/-- **The matrix of a named slot** at an assignment agreeing with the slots. -/
theorem aug_pos {lay : EvenLayout} {M : SlotName → FM} {M' : ℕ → FM} (hag : F.Agrees ex lay M M') {n : SlotName}
    (h : n ∈ F.slotNames) :
    (evenAug (F.parts.shapeWith ex) lay).mat M' (F.pos n) = fbox (F.szOf n).1 (F.szOf n).2 (F.fullM M n) := by
  rw [hag _ (F.pos_lt' h), mat_pos]
  exact h

/-- Under the agreement of two assignments, the entries of the slot of every slot name agree. -/
theorem aug_pos_entry {lay : EvenLayout} {M : SlotName → FM} {M' : ℕ → FM} (hag : F.Agrees ex lay M M')
    {n : SlotName} (h : n ∈ F.slotNames) {i j : ℕ} (hi : i < (F.szOf n).1) (hj : j < (F.szOf n).2) :
    (evenAug (F.parts.shapeWith ex) lay).mat M' (F.pos n) i j = F.fullM M n i j := by
  rw [F.aug_pos ex hag h]
  exact ite_eq_left ⟨hi, hj⟩

/-! ### Membership of the names -/

section Mem

variable {F}

/-- Every base name is a slot name. -/
theorem mem_base {n : SlotName} (h : n ∈ namesBase) : n ∈ F.slotNames := by
  simp only [slotNames, List.mem_append, h, true_or]

/-- The Hadamard slot is a slot name. -/
theorem mem_had : SlotName.had ∈ F.slotNames := mem_base (by simp [namesBase])
/-- The cross slot is a slot name. -/
theorem mem_cross : SlotName.cross ∈ F.slotNames := mem_base (by simp [namesBase])
/-- The all-ones slot is a slot name. -/
theorem mem_ones : SlotName.ones ∈ F.slotNames := mem_base (by simp [namesBase])
/-- The unit scalar slot is a slot name. -/
theorem mem_one : SlotName.one ∈ F.slotNames := mem_base (by simp [namesBase])
/-- The `ζ` slot is a slot name. -/
theorem mem_zeta : SlotName.zeta ∈ F.slotNames := mem_base (by simp [namesBase])
/-- The edge slot is a slot name. -/
theorem mem_edge : SlotName.edge ∈ F.slotNames := mem_base (by simp [namesBase])
/-- The edge column slot is a slot name. -/
theorem mem_edgeJ : SlotName.edgeJ ∈ F.slotNames := mem_base (by simp [namesBase])

/-- Every letter slot name is a slot name. -/
theorem mem_letters {n : SlotName} (h : n ∈ F.namesLetters) : n ∈ F.slotNames := by
  simp only [slotNames, List.mem_append, h, true_or, or_true]

/-- Every passage slot of a letter below `nL` is a slot name. -/
theorem mem_pass {x : ℕ} (hx : x < F.nL) (sh o : Bool) : SlotName.pass x sh o ∈ F.slotNames :=
  mem_letters (List.mem_flatMap.2 ⟨x, List.mem_range.2 hx, by cases sh <;> cases o <;> simp⟩)

/-- Every cup slot of a letter below `nL` is a slot name. -/
theorem mem_cup {x : ℕ} (hx : x < F.nL) (b : Bool) : SlotName.cup x b ∈ F.slotNames :=
  mem_letters (List.mem_flatMap.2 ⟨x, List.mem_range.2 hx, by cases b <;> simp⟩)

/-- Every unit slot of a unit dimension is a slot name. -/
theorem mem_unit {d a : ℕ} (hd : d ∈ F.unitDims) (ha : a < d) : SlotName.unit d a ∈ F.slotNames := by
  have h : SlotName.unit d a ∈ F.namesUnits := List.mem_flatMap.2 ⟨d, hd, List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩⟩
  simp only [slotNames, List.mem_append, h, true_or, or_true]

/-- Every current name is a slot name. -/
theorem mem_curs {n : SlotName} (h : n ∈ F.namesCurs) : n ∈ F.slotNames := by
  simp only [slotNames, List.mem_append, h, true_or, or_true]

/-- Every current decoder slot below `nC` is a slot name. -/
theorem mem_rdec {i : ℕ} (hi : i < F.nC) : SlotName.rdec i ∈ F.slotNames :=
  mem_curs (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, by simp⟩)

/-- Every vacuum slot below `nC` is a slot name. -/
theorem mem_vac {i : ℕ} (hi : i < F.nC) : SlotName.vac i ∈ F.slotNames :=
  mem_curs (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, by simp⟩)

/-- The vector, transposed vector and join column slots of every grade are slot names. -/
theorem mem_strs {sh : Bool} {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ F.N) :
    SlotName.vec sh j ∈ F.slotNames ∧ SlotName.vecT sh j ∈ F.slotNames ∧ SlotName.jnCol sh j ∈ F.slotNames ∧
      SlotName.jnJ sh j ∈ F.slotNames := by
  have key : ∀ n ∈ [SlotName.vec sh j, .vecT sh j, .jnCol sh j, .jnJ sh j], n ∈ F.slotNames := by
    intro n hn
    have h : n ∈ F.namesStrs := by
      refine List.mem_flatMap.2 ⟨sh, by cases sh <;> simp, List.mem_flatMap.2 ⟨j - 1, List.mem_range.2 (by omega), ?_⟩⟩
      rw [Nat.sub_add_cancel h1]
      exact hn
    simp only [slotNames, List.mem_append, h, true_or, or_true]
  exact ⟨key _ (by simp), key _ (by simp), key _ (by simp), key _ (by simp)⟩

/-- The decoder, column and join slots of every vertex are slot names. -/
theorem mem_vns {sh : Bool} {n : ℕ} (hn : n < F.nV sh) :
    SlotName.vdec sh n ∈ F.slotNames ∧ SlotName.vnCol sh n ∈ F.slotNames ∧ SlotName.vnJ sh n ∈ F.slotNames := by
  have key : ∀ m ∈ [SlotName.vdec sh n, .vnCol sh n, .vnJ sh n], m ∈ F.slotNames := by
    intro m hm
    have h : m ∈ F.namesVns :=
      List.mem_flatMap.2 ⟨sh, by cases sh <;> simp, List.mem_flatMap.2 ⟨n, List.mem_range.2 hn, hm⟩⟩
    simp only [slotNames, List.mem_append, h, true_or, or_true]
  exact ⟨key _ (by simp), key _ (by simp), key _ (by simp)⟩

/-- The two slots of every product are slot names. -/
theorem mem_prods {p : ℕ} (hp : p < F.nP) : SlotName.prodR p ∈ F.slotNames ∧ SlotName.prodS p ∈ F.slotNames := by
  have key : ∀ m ∈ [SlotName.prodR p, .prodS p], m ∈ F.slotNames := by
    intro m hm
    have h : m ∈ F.namesProds := List.mem_flatMap.2 ⟨p, List.mem_range.2 hp, hm⟩
    simp only [slotNames, List.mem_append, h, true_or, or_true]
  exact ⟨key _ (by simp), key _ (by simp)⟩

/-- The two slots of every transfer are slot names. -/
theorem mem_trans {t : ℕ} (ht : t < F.nT) : SlotName.transB t ∈ F.slotNames ∧ SlotName.transS t ∈ F.slotNames := by
  have key : ∀ m ∈ [SlotName.transB t, .transS t], m ∈ F.slotNames := by
    intro m hm
    have h : m ∈ F.namesTrans := List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, hm⟩
    simp only [slotNames, List.mem_append, h, true_or, or_true]
  exact ⟨key _ (by simp), key _ (by simp)⟩

/-- Every piece slot below `nTag` is a slot name. -/
theorem mem_piece {i : ℕ} (hi : i < F.nTag) : SlotName.piece i ∈ F.slotNames := by
  have h : SlotName.piece i ∈ F.namesPieces := List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
  simp only [slotNames, List.mem_append, h, true_or, or_true]

/-- Every block slot in range is a slot name. -/
theorem mem_blk {c l k : ℕ} (hc : c ≤ F.nrem) (hl : l < F.nrem) (hk : k < F.bm c l) :
    SlotName.blk c l k ∈ F.slotNames := by
  have h : SlotName.blk c l k ∈ F.namesBlks := List.mem_flatMap.2 ⟨c, List.mem_range.2 (by omega),
    List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩⟩
  simp only [slotNames, List.mem_append, h, true_or, or_true]

/-- The column slot of every generator is a slot name. -/
theorem mem_genCol {g : ℕ} (hg : g < F.nG) : SlotName.genCol g ∈ F.slotNames := by
  have h : SlotName.genCol g ∈ F.namesGens := List.mem_flatMap.2 ⟨g, List.mem_range.2 hg, List.mem_cons_self⟩
  simp only [slotNames, List.mem_append, h, true_or, or_true]

/-- Every term slot of a generator is a slot name. -/
theorem mem_genJ {g t : ℕ} (hg : g < F.nG) (ht : t < (F.gen g).2.length) : SlotName.genJ g t ∈ F.slotNames := by
  have h : SlotName.genJ g t ∈ F.namesGens := List.mem_flatMap.2 ⟨g, List.mem_range.2 hg,
    List.mem_cons_of_mem _ (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩)⟩
  simp only [slotNames, List.mem_append, h, true_or, or_true]

/-- Every action slot of a listed letter is a slot name. -/
theorem mem_act {c : ℕ} (hc : c ≤ F.dims.length) : SlotName.act c ∈ F.slotNames := by
  have h : SlotName.act c ∈ F.namesActs := List.mem_map.2 ⟨c, List.mem_range.2 (by omega), rfl⟩
  simp only [slotNames, List.mem_append, h, or_true]

end Mem

/-! ### The dimensions -/

/-- The frame has one dimension per remainder. -/
theorem length_dims : F.dims.length = F.nrem := by
  simp [dims, nrem, List.length_flatMap]
  ring

/-- The dimension of the remainder of a name is the name dimension. -/
theorem dims_name {r : ℕ} (hr : r < F.nN) : F.dims.getD r 0 = F.ndim r := by
  rw [dims, getD_append_left _ _ _ (by simpa using hr), List.getD_eq_getElem _ _ (by simpa using hr),
    List.getElem_map, List.getElem_range]

/-- The dimension of the remainder of a letter is the letter dimension. -/
theorem dims_letter {x : ℕ} (hx : x < F.nL) (b : Bool) : F.dims.getD (pieceRem F.nN (x, b)) 0 = F.ldim x := by
  have e : pieceRem F.nN (x, b) = ((List.range F.nN).map F.ndim).length + (x * 2 + if b then 1 else 0) := by
    simp only [pieceRem, List.length_map, List.length_range]
    ring
  rw [dims, e, getD_append_right, getD_flatMap_replicate (List.range F.nL) 2 F.ldim 0 0 (by simpa using hx)
    (by cases b <;> simp), List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_range]

/-- Below `nL`, the frame letter dimension is the listed letter dimension. -/
theorem dimL_of_lt {x : ℕ} (hx : x < F.nL) : F.dimL x = F.ldim x := by simp [dimL, hx]

/-! ### The roles of the table -/

/-- The letter roles list the letter records of the letters below `nL`. -/
theorem roles_letters : F.roles.letters = (List.range F.nL).map F.letterRec := rfl

/-- There are `nL` letter roles. -/
theorem length_letters : F.roles.letters.length = F.nL := by simp [roles_letters]

/-- The letter role of a letter is its letter record. -/
theorem roles_letter {x : ℕ} (hx : x < F.nL) : F.roles.letter x = F.letterRec x := by
  rw [EvenRoles.letter, roles_letters, List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_map,
    List.getElem_range]

/-- The dimension function of the roles is the frame letter dimension. -/
theorem roles_dim : F.roles.dim = F.dimL := by
  funext x
  by_cases hx : x < F.nL
  · rw [EvenRoles.dim, F.roles_letter hx, dimL, ite_eq_left hx]
    rfl
  · rw [EvenRoles.dim, EvenRoles.letter, roles_letters, List.getD_eq_default _ _ (by simpa using hx), dimL,
      ite_eq_right hx]
    rfl

/-- Below `nL`, the role dimension of a letter is its listed dimension. -/
theorem roles_dim_of_lt {x : ℕ} (hx : x < F.nL) : F.roles.dim x = F.ldim x := by
  rw [roles_dim, F.dimL_of_lt hx]

/-- The passage slot of a letter role is the position of its passage slot name. -/
theorem roles_slot {x : ℕ} (hx : x < F.nL) (sh o : Bool) : F.roles.slot sh (x, o) = F.pos (.pass x sh o) := by
  cases sh <;> cases o <;> simp [EvenRoles.slot, F.roles_letter hx, letterRec]

/-- The Hadamard slot of the roles is the position of the Hadamard slot name. -/
theorem roles_hslot : F.roles.hslot = F.pos .had := rfl

/-- The cross slot of the roles is the position of the cross slot name. -/
theorem roles_crossSlot_one : F.roles.crossSlot 1 = F.pos .cross := rfl

/-- The roles list no coupons. -/
theorem roles_coupons : F.roles.coupons = [] := rfl

/-- The decoders of the roles are the frame decoders. -/
theorem roles_decoders : F.roles.decoders = F.decs := rfl

/-- The path of every letter role is `(1, 1)`. -/
theorem rolePath_eq {x : ℕ} (hx : x < F.nL) : rolePath F.roles x = (1, 1) := by
  rw [rolePath, F.roles_letter hx]
  rfl

/-- Searching a list for a member `d` finds `d`. -/
theorem find_key : ∀ {l : List ℕ} {d : ℕ}, d ∈ l → l.find? (fun e => decide (e = d)) = some d
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, d, h => by
    by_cases had : a = d
    · subst had
      simp
    · have h' : d ∈ l := (List.mem_cons.1 h).resolve_left (Ne.symm had)
      simp only [List.find?_cons, had, decide_false]
      exact find_key h'

/-- The unit slots of the roles are the positions of the unit slot names. -/
theorem roles_unitSlots {d a : ℕ} (hd : d ∈ F.unitDims) (ha : a < d) : F.roles.unitSlots d a = F.pos (.unit d a) := by
  have hu : F.roles.units.find? (fun e => decide (e.1 = d)) =
      some (d, (List.range d).map fun a => F.pos (.unit d a)) := by
    show (F.unitDims.map fun d => (d, (List.range d).map fun a => F.pos (.unit d a))).find? _ = _
    rw [List.find?_map]
    have e : ((fun e : ℕ × List ℕ => decide (e.1 = d)) ∘ fun d => (d, (List.range d).map fun a => F.pos (.unit d a))) =
        fun e => decide (e = d) := rfl
    rw [e, find_key hd]
    rfl
  rw [EvenRoles.unitSlots, hu]
  simp [List.getElem?_range ha]

/-! ### The decoders -/

/-- The frame has `nDec` decoders. -/
theorem length_decs : F.decs.length = F.nDec := by
  simp [decs, nDec, nV]
  ring

/-- The decoder at `2 + i` reads the current `i` through its decoder slot. -/
theorem decs_rdec {i : ℕ} (hi : i < F.nC) :
    F.decs.getD (2 + i) default = (0, (F.cur i).1, [((F.cur i).2.1.1, !(F.cur i).2.1.2)], F.pos (.rdec i)) := by
  rw [decs, List.append_assoc, List.append_assoc]
  rw [show 2 + i = ([(0, false, [], F.pos .ones), (0, true, [], F.pos .ones)] : List RoleDecoder).length + i from rfl,
    getD_append_right, getD_append_left _ _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi),
    List.getElem_map, List.getElem_range]

/-- The decoder of a vertex reads its vertex letter through its decoder slot. -/
theorem decs_vdec {sh : Bool} {n : ℕ} (hn : n < F.nV sh) :
    F.decs.getD (F.vdecIdx sh n) default = (0, sh, [((F.vn sh n).2.2.1, true)], F.pos (.vdec sh n)) := by
  cases sh
  · have e : F.vdecIdx false n = ([(0, false, [], F.pos .ones), (0, true, [], F.pos .ones)] ++
        (List.range F.nC).map (fun i => ((0 : ℕ), (F.cur i).1, [((F.cur i).2.1.1, !(F.cur i).2.1.2)],
          F.pos (.rdec i))) : List RoleDecoder).length + n := by
      simp [vdecIdx, nC]
      omega
    rw [decs, List.append_assoc (_ ++ _), e, getD_append_right, getD_append_left _ _ _ (by simpa using hn),
      List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_map, List.getElem_range]
  · have e : F.vdecIdx true n = ([(0, false, [], F.pos .ones), (0, true, [], F.pos .ones)] ++
        (List.range F.nC).map (fun i => ((0 : ℕ), (F.cur i).1, [((F.cur i).2.1.1, !(F.cur i).2.1.2)],
          F.pos (.rdec i))) ++ (List.range (F.nV false)).map (fun n => ((0 : ℕ), false,
          [((F.vn false n).2.2.1, true)], F.pos (.vdec false n))) : List RoleDecoder).length + n := by
      simp [vdecIdx, nC, nV]
      omega
    rw [decs, e, getD_append_right, List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_map,
      List.getElem_range]

/-- The decoder index of every vertex is in range. -/
theorem vdecIdx_lt {sh : Bool} {n : ℕ} (hn : n < F.nV sh) : F.vdecIdx sh n < F.decs.length := by
  rw [length_decs, vdecIdx, nDec]
  cases sh <;> simp at hn ⊢ <;> omega

/-- **The decoders of the frame**: the two decoders of the unit, the readers and the decoders of the vertex
coupons. -/
theorem mem_decs {D' : RoleDecoder} (h : D' ∈ F.decs) :
    D' = (0, false, [], F.pos .ones) ∨ D' = (0, true, [], F.pos .ones) ∨
      (∃ i < F.nC, D' = (0, (F.cur i).1, [((F.cur i).2.1.1, !(F.cur i).2.1.2)], F.pos (.rdec i))) ∨
      ∃ sh, ∃ n < F.nV sh, D' = (0, sh, [((F.vn sh n).2.2.1, true)], F.pos (.vdec sh n)) := by
  simp only [decs, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at h
  rcases h with (((h | h) | ⟨i, hi, rfl⟩) | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨i, hi, rfl⟩))
  · exact .inr (.inr (.inr ⟨false, n, hn, rfl⟩))
  · exact .inr (.inr (.inr ⟨true, n, hn, rfl⟩))

/-! ### The entrance -/

/-- The `ζ` slot of the entrance roles is the position of the `ζ` slot name. -/
theorem ent_zslot : F.entRoles.zslot = F.pos .zeta := rfl

/-- The gauge slot of the entrance roles is the position of the all-ones slot name. -/
theorem ent_gauge (sh : Bool) : F.entRoles.gauge sh = F.pos .ones := by cases sh <;> rfl

/-- The strings of the entrance roles are the frame strings. -/
theorem ent_strings (sh : Bool) : F.entRoles.strings sh = F.strings sh := by cases sh <;> rfl

/-- The frame has `N` strings on each shore. -/
theorem length_strings (sh : Bool) : (F.strings sh).length = F.N := by simp [strings]

/-- The string of grade `j` of the entrance roles is the string letter with its vector slots. -/
theorem ent_str {sh : Bool} {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ F.N) :
    F.entRoles.str sh j = ([(F.xs sh j, false)], F.pos (.vec sh j), F.pos (.vecT sh j)) := by
  rw [EntRoles.str, ent_strings, strings, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
    List.getElem_range, Nat.sub_add_cancel h1]

/-- The edge slot of the entrance roles is the position of the edge slot name. -/
theorem ent_edge : F.entRoles.edge = F.pos .edge := rfl

/-- The edge constant slot of the entrance roles is the unit scalar slot. -/
theorem ent_econst : F.entRoles.econst = F.pos .one := rfl

/-- The edge inverse slot of the entrance roles is the unit scalar slot. -/
theorem ent_einv : F.entRoles.einv = F.pos .one := rfl

/-! ### The coupons -/

/-- The joins of the coupon roles are the join coupons of grades `1, …, N`. -/
theorem cpn_jns (sh : Bool) : F.cpnRoles.jns sh = (List.range F.N).map fun j => F.jnCp sh (j + 1) := by
  cases sh <;> rfl

/-- The join of grade `j` of the coupon roles is the join coupon of grade `j`. -/
theorem cpn_jn {sh : Bool} {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ F.N) : F.cpnRoles.jn sh j = F.jnCp sh j := by
  rw [CpnRoles.jn, cpn_jns, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
    Nat.sub_add_cancel h1]

/-- The vertex coupons of the coupon roles are those of the vertices below `nV`. -/
theorem cpn_vns (sh : Bool) : F.cpnRoles.vns sh = (List.range (F.nV sh)).map (F.vnCp sh) := by
  cases sh <;> rfl

/-- There are `nV sh` vertex coupons on each shore. -/
theorem length_cpn_vns (sh : Bool) : (F.cpnRoles.vns sh).length = F.nV sh := by simp [cpn_vns]

/-- The `n`-th vertex coupon of the coupon roles is the vertex coupon of `n`. -/
theorem cpn_vn {sh : Bool} {n : ℕ} (hn : n < F.nV sh) : (F.cpnRoles.vns sh).getD n default = F.vnCp sh n := by
  rw [cpn_vns, List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_map, List.getElem_range]

/-- The edge normal form of the coupon roles is the edge coupon. -/
theorem cpn_edgeNF : F.cpnRoles.edgeNF = F.edgeCp := rfl

/-! ### The banks -/

/-- The currents of the bank roles are the roles of the currents below `nC`. -/
theorem bank_curs : F.bankRoles.curs = (List.range F.nC).map F.curRole := rfl

/-- There are `nC` bank currents. -/
theorem length_bank_curs : F.bankRoles.curs.length = F.nC := by simp [bank_curs]

/-- The `i`-th bank current is the role of current `i`. -/
theorem bank_cur {i : ℕ} (hi : i < F.nC) : F.bankRoles.cur i = F.curRole i := by
  rw [BankRoles.cur, bank_curs, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

/-- The products of the bank roles are the roles of the products below `nP`. -/
theorem bank_prods : F.bankRoles.prods = (List.range F.nP).map F.prodRole := rfl

/-- The transfers of the bank roles are the roles of the transfers below `nT`. -/
theorem bank_trans : F.bankRoles.trans = (List.range F.nT).map F.transRole := rfl

/-- The readers of the bank roles pair each current `i` with decoder `2 + i`. -/
theorem bank_readers : F.bankRoles.readers = (List.range F.nC).map fun i => (i, 2 + i) := rfl

/-- The current scalar slot of the bank roles is the unit scalar slot. -/
theorem bank_cslot (sh : Bool) : F.bankRoles.cslot sh = F.pos .one := by cases sh <;> rfl

/-- The current inverse slot of the bank roles is the unit scalar slot. -/
theorem bank_cinv (sh : Bool) : F.bankRoles.cinv sh = F.pos .one := by cases sh <;> rfl

/-! ### The decoders of the unit, the pieces, the cups and the names -/

/-- The unit decoder on a shore reads the empty word through the all-ones slot. -/
theorem udec_eq (sh : Bool) : udec F.roles udecRoles sh = (0, sh, [], F.pos .ones) := by
  rw [udec, roles_decoders]
  cases sh <;> rfl

/-- The remainder of a letter in the piece roles is its piece remainder. -/
theorem pRoles_rem {x : ℕ} (hx : x < F.nL) (b : Bool) : F.pRoles.rem (x, b) = pieceRem F.nN (x, b) :=
  pieceRoles_rem F.nN F.nL F.decs hx b

/-- The kind count of the piece roles is one. -/
theorem pRoles_kindR : F.pRoles.1 = 1 := rfl

/-- The `i`-th tag of the piece roles is the `i`-th piece tag. -/
theorem pRoles_tag (i : ℕ) : F.pRoles.tag i = (pieceTags F.nL F.decs).getD i default := rfl

/-- There are `nTag` piece tags. -/
theorem length_tags : (pieceTags F.nL F.decs).length = F.nTag := by
  rw [length_pieceTags, length_decs, nTag]

/-- The cup slot of a letter in the cup roles is the position of its cup slot name. -/
theorem cupSlot_eq {x : ℕ} (hx : x < F.nL) (b : Bool) : cupSlot F.gRoles (x, b) = F.pos (.cup x b) := by
  have h : F.gRoles.getD x (0, 0) = (F.pos (.cup x false), F.pos (.cup x true)) := by
    rw [gRoles, List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_map, List.getElem_range]
  cases b <;> simp only [cupSlot, h, Bool.false_eq_true, ↓reduceIte]

/-- There are `nL` cup roles. -/
theorem length_gRoles : F.gRoles.length = F.nL := by simp [gRoles]

/-- The path of name `k ≤ nN` in the normal form roles is the frame path. -/
theorem nRoles_path {k : ℕ} (hk : k ≤ F.nN) : F.nRoles.path k = F.path k := by
  rw [NRoles.path, nRoles, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]

/-- The generators of the normal form roles are the roles of the generators below `nG`. -/
theorem nRoles_gens : F.nRoles.2 = (List.range F.nG).map F.genRole := rfl

/-! ### The layout and the shape -/

/-- The layout of the frame has `nN` names. -/
theorem lay_nN : F.lay.nN = F.nN := rfl
/-- The layout of the frame has two kinds, both of dimension `q`. -/
theorem lay_kinds : F.lay.kinds = [F.q, F.q] := rfl
/-- The marked kind of the frame layout is `0`. -/
theorem lay_mk : F.lay.mk = 0 := rfl
/-- The pieces of the frame layout are the frame pieces. -/
theorem lay_pieces : F.lay.pieces = F.pieces := rfl
/-- The colour count of the frame layout is `q₀`. -/
theorem lay_q : F.lay.q = F.q₀ := rfl
/-- The grade count of the frame layout is `N`. -/
theorem lay_N : F.lay.N = F.N := rfl
/-- The pair dimension of the frame layout is `q`. -/
theorem lay_P : F.lay.P = F.q := rfl
/-- Kind `1` of the frame layout has dimension `q`. -/
theorem lay_kd_one : F.lay.kd 1 = F.q := rfl

/-- The frame has `nTag` pieces. -/
theorem length_pieces : F.pieces.length = F.nTag := by simp [pieces]

/-- The letter dimensions of the frame shape are the frame dimensions. -/
theorem dims_shape : (F.parts.shapeWith ex).dims = F.dims := rfl
/-- The shape of the parts has no symmetric letters. -/
theorem nsym_shape : (F.parts.shapeWith ex).nsym = 0 := rfl
/-- The frame shape has a one-dimensional reference. -/
theorem kdim_shape : (F.parts.shapeWith ex).kdim = 1 := rfl
/-- The category generators of the frame shape are the frame generators. -/
theorem catGens_shape : (F.parts.shapeWith ex).catGens = F.catGens := rfl
/-- The encoding blocks of the frame shape are the frame blocks. -/
theorem eblocks_shape : (F.parts.shapeWith ex).eblocks = F.eblocks := rfl
/-- The left action table of the shape of the parts is that of the frame. -/
theorem actL_shape : (F.parts.shapeWith ex).actL = F.actL := rfl
/-- The right action table of the shape of the parts is the left action table of the frame. -/
theorem actR_shape : (F.parts.shapeWith ex).actR = F.actL := rfl

/-- The frame shape has `nrem` remainders. -/
theorem nrem_shape : (F.parts.shapeWith ex).nrem = F.nrem := by
  rw [Shape.nrem, dims_shape, nsym_shape, length_dims, Nat.sub_zero]

/-- The `r`-th letter dimension of the frame shape is the `r`-th frame dimension. -/
theorem dim_shape (r : ℕ) : (F.parts.shapeWith ex).dim r = F.dims.getD r 0 := rfl

/-- The code dimension of `c` in the frame shape is the frame dimension of `c`. -/
theorem dimC_shape (c : ℕ) : dimC (F.parts.shapeWith ex) c = F.cdimF c := rfl

/-- The letter dimension of `c` in the frame shape is the frame dimension of `c`. -/
theorem cdim_shape (c : ℕ) : (F.parts.shapeWith ex).cdim c = F.cdimF c := rfl

/-- The encoding blocks at a code are the block codes with their block slots. -/
theorem eblocks_getD {c : ℕ} (hc : c ≤ F.nrem) : F.eblocks.getD c [] = (List.range F.nrem).map fun l =>
    (List.range (F.bm c l)).map fun k => (F.bcode c l k, [0], F.pos (.blk c l k)) := by
  rw [eblocks, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]

/-- The encoding block of `(c, l)` in range lists the block slots of `(c, l)`. -/
theorem eblk_shape {c l : ℕ} (hc : c ≤ F.nrem) (hl : l < F.nrem) :
    (F.parts.shapeWith ex).eblk c l =
      (List.range (F.bm c l)).map fun k => (F.bcode c l k, [0], F.pos (.blk c l k)) := by
  rw [Shape.eblk, eblocks_shape, F.eblocks_getD hc, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map,
    List.getElem_range]

/-- The encoding block of `(c, l)` out of range is empty. -/
theorem eblk_shape_out {c l : ℕ} (h : ¬ (c ≤ F.nrem ∧ l < F.nrem)) : (F.parts.shapeWith ex).eblk c l = [] := by
  rw [Shape.eblk, eblocks_shape]
  by_cases hc : c ≤ F.nrem
  · have hl : ¬ l < F.nrem := fun hl => h ⟨hc, hl⟩
    rw [F.eblocks_getD hc, List.getD_eq_default _ _ (by simpa using hl)]
  · have h1 : F.eblocks.getD c [] = [] := by rw [eblocks, List.getD_eq_default _ _ (by simp; omega)]
    rw [h1]
    rfl

/-- The left action at a code is the action slot of that code. -/
theorem actL_getD {c : ℕ} (hc : c ≤ F.dims.length) : F.actL.getD c [] = [F.pos (.act c)] := by
  rw [actL, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]

/-- The left action slot of every listed letter is its action slot. -/
theorem actLIdx_shape {c : ℕ} (hc : c ≤ F.dims.length) : (F.parts.shapeWith ex).actLIdx c 0 = F.pos (.act c) := by
  rw [Shape.actLIdx, actL_shape, F.actL_getD hc, List.getD_cons_zero]

/-- The right action slot of every listed letter is its action slot. -/
theorem actRIdx_shape {c : ℕ} (hc : c ≤ F.dims.length) : (F.parts.shapeWith ex).actRIdx c 0 = F.pos (.act c) := by
  rw [Shape.actRIdx, actR_shape, F.actL_getD hc, List.getD_cons_zero]

end CertFrame

end SymPlGH.Decision.Even.Exist
