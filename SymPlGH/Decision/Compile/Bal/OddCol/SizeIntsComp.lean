module

public import SymPlGH.Decision.Compile.Bal.OddCol.SizeInts

/-!
# The size integers of the odd column supply are computable

Theorems 44.4 and 45.2 with Lemma 43.8 (all the bounds are effective): the
integers of `SizeInts` are primitive recursive in the integers `x` of the code and the further bounds, except the size
of the grading part, which is computable (`oGP_computable`, `oExtN_computable`). The lemmas take the arguments as
primitive recursive functions of a common parameter, so that they compose.

* `oddGensN_primrec'`, `oddLeafN_primrec'`, `oddCycN_primrec'`, `colPreB_primrec'`, `decPartB_primrec'`,
  `ansCardB_primrec'`, `colDataB_primrec'`, `offSB_primrec'`: the bounds of the generators, the leaves, the cyclic
  datum, the column part, the decoding slots, the bent normal forms, the codes of the column table and the slot offsets;
* `oQ_primrec'` … `oS_primrec'`: the integers of the code;
* `oN0_primrec'`, `oSlotX_primrec'`, `oSlotLt_primrec'`, `oGl_primrec'`, `oTL_primrec'`, `oCD_primrec'`: the slots,
  their entries and the codes of the column table;
* `oGP_computable'`, `oExtN_computable'`, `oGP_computable`, `oExtN_computable`: the grading part and the data of
  the extension.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open SymPlGH.Decision.Bounded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut SymPlGH.Algorithm

section Prim

variable {α : Type} [Primcodable α]

/-! ### The arithmetic bounds -/

/-- `oddGensN` is primitive recursive in its arguments. -/
theorem oddGensN_primrec' {fq fh : α → ℕ} (hq : Primrec fq) (hh : Primrec fh) :
    Primrec fun a => oddGensN (fq a) (fh a) :=
  (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (primrec₂_natPow.comp hh (Primrec.const 2))) (Primrec.nat_mul.comp (Primrec.const 2) hh)) (Primrec.const 5))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hh) (Primrec.nat_mul.comp (Primrec.nat_mul.comp hh
      (Primrec.succ.comp hq)) (primrec₂_natPow.comp (Primrec.succ.comp hh) hq)))).of_eq fun _ => rfl

/-- `oddLeafN` is primitive recursive in its arguments. -/
theorem oddLeafN_primrec' {f : α → OddInts} (hf : Primrec f) : Primrec fun a => oddLeafN (f a) := by
  have hg := oddGensN_primrec' (Primrec.fst.comp hf) (Primrec.fst.comp (Primrec.snd.comp hf))
  have hfac := (factF_primrec.comp (oddTableQ_primrec' hf)).of_eq fun a => factF_eq (oddTableQ (f a).1 (f a).2.1)
  exact (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.const 2) hg)) (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.fst.comp (Primrec.snd.comp hf)))) (primrec₂_natPow.comp hfac (Primrec.const 2))).of_eq fun _ => rfl

/-- `oddCycN` is primitive recursive in its arguments. -/
theorem oddCycN_primrec' {fq fh : α → ℕ} (hq : Primrec fq) (hh : Primrec fh) :
    Primrec fun a => oddCycN (fq a) (fh a) := by
  have hP := Primrec.nat_mul.comp hh (Primrec.nat_mul.comp (Primrec.succ.comp hq)
    (primrec₂_natPow.comp (Primrec.succ.comp hh) hq))
  have hR := Primrec.nat_add.comp (Primrec.nat_add.comp hh (Primrec.nat_mul.comp hq (Primrec.succ.comp hh)))
    (Primrec.const 1)
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp hh hh) hq) (Primrec.nat_mul.comp hq (Primrec.nat_add.comp (Primrec.nat_mul.comp hq
      (Primrec.succ.comp hh)) (Primrec.const 1)))) (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_mul.comp hP hR))) hP).of_eq fun _ => rfl

/-- `colPreB` is primitive recursive in its arguments. -/
theorem colPreB_primrec' {fk fc fL fM : α → ℕ} (hk : Primrec fk) (hc : Primrec fc) (hL : Primrec fL)
    (hM : Primrec fM) : Primrec fun a => colPreB (fk a) (fc a) (fL a) (fM a) :=
  (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hk (Primrec.const 6)) hc)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp hc hc)) (Primrec.nat_mul.comp (Primrec.const 2) hc)) hL) hM)).of_eq fun _ => rfl

/-- `decPartB` is primitive recursive in its arguments. -/
theorem decPartB_primrec' {fc fI fU fNa fWa fB : α → ℕ} (hc : Primrec fc) (hI : Primrec fI) (hU : Primrec fU)
    (hNa : Primrec fNa) (hWa : Primrec fWa) (hB : Primrec fB) :
    Primrec fun a => decPartB (fc a) (fI a) (fU a) (fNa a) (fWa a) (fB a) := by
  have hIU := primrec₂_natPow.comp (Primrec.succ.comp hI) hU
  have hB3 := primrec₂_natPow.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hB hB) hB)) hWa
  exact (Primrec.nat_mul.comp hc (Primrec.nat_mul.comp (Primrec.nat_mul.comp hI hI) (Primrec.nat_mul.comp hIU
    (Primrec.nat_mul.comp hIU (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hNa) hB3))))).of_eq
    fun _ => rfl

/-- `Graded.nobjK` is primitive recursive in its arguments. -/
theorem nobjK_primrec' {fN fM fS fE : α → ℕ} (hN : Primrec fN) (hM : Primrec fM) (hS : Primrec fS)
    (hE : Primrec fE) : Primrec fun a => Graded.nobjK (fN a) (fM a) (fS a) (fE a) :=
  (Primrec.nat_mul.comp hN (primrec₂_natPow.comp hN (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.succ.comp hE)
    (primrec₂_natPow.comp hM (Primrec.succ.comp (Primrec.nat_mul.comp hS hE)))) (Primrec.nat_mul.comp hS
      (primrec₂_natPow.comp hM hS))))).of_eq fun _ => rfl

/-- `GradTab.ansCardB` is primitive recursive in its arguments. -/
theorem ansCardB_primrec' {fN fW fS fd : α → ℕ} (hN : Primrec fN) (hW : Primrec fW) (hS : Primrec fS)
    (hd : Primrec fd) : Primrec fun a => GradTab.ansCardB (fN a) (fW a) (fS a) (fd a) := by
  have hd4 := Primrec.nat_add.comp hd (Primrec.const 4)
  have hSd := Primrec.nat_mul.comp hS hd4
  have hWS := primrec₂_natPow.comp hW hSd
  have hE := Primrec.nat_mul.comp hSd hWS
  exact (Primrec.nat_mul.comp (Primrec.nat_mul.comp (primrec₂_natPow.comp (nobjK_primrec' hN hW hS hd4) hd4)
    (primrec₂_natPow.comp (Primrec.nat_mul.comp hN (primrec₂_natPow.comp hN (Primrec.nat_mul.comp hW hE)))
      (redB_primrec' hSd))) (primrec₂_natPow.comp hN hE)).of_eq fun _ => rfl

/-- `colDataB` is primitive recursive in its arguments. -/
theorem colDataB_primrec' {fl fc fU fM fL : α → ℕ} (hl : Primrec fl) (hc : Primrec fc) (hU : Primrec fU)
    (hM : Primrec fM) (hL : Primrec fL) : Primrec fun a => colDataB (fl a) (fc a) (fU a) (fM a) (fL a) :=
  (Primrec.nat_add.comp hl (Primrec.nat_add.comp hl (Primrec.nat_add.comp (Primrec.nat_mul.comp hc
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hU (Primrec.succ.comp hl)) (Primrec.const 1)))
    (Primrec.nat_add.comp hM (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hc hc)) (Primrec.nat_mul.comp (Primrec.const 2) hc))
      hL) (Primrec.nat_add.comp (Primrec.nat_mul.comp hM (Primrec.succ.comp hc)) (Primrec.const 1))))))).of_eq
    fun _ => rfl

/-- `offSB` is primitive recursive in its arguments. -/
theorem offSB_primrec' {fT fO fD fF fB fN fW fS : α → ℕ} (hT : Primrec fT) (hO : Primrec fO) (hD : Primrec fD)
    (hF : Primrec fF) (_hB : Primrec fB) (hN : Primrec fN) (_hW : Primrec fW) (_hS : Primrec fS) :
    Primrec fun a => offSB ⟨fT a, fO a, fD a, fF a, fB a, fN a, fW a, fS a⟩ := by
  have hR := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) hF) hF)
    (Primrec.nat_mul.comp (Primrec.const 3) hF)
  have hI := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const 2) hF) (Primrec.nat_add.comp (Primrec.const 4)
      (Primrec.nat_mul.comp (Primrec.nat_add.comp hT (Primrec.const 1)) hN))) (Primrec.nat_mul.comp hR
        (Primrec.nat_add.comp hN (Primrec.const 3)))) (Primrec.nat_mul.comp hN (Primrec.nat_add.comp hN
          (Primrec.const 3)))) hN
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp hD (Primrec.nat_mul.comp hO
    (Primrec.nat_mul.comp (Primrec.const 2) hD))) hI).of_eq fun _ => rfl

/-! ### The integers of the code -/

variable {f : α → OddInts} (hf : Primrec f)
include hf

/-- `oQ` is primitive recursive as a function of the tuple of its arguments. -/
theorem oQ_primrec' : Primrec fun a => oQ (f a) := (oddTableQ_primrec' hf).of_eq fun _ => rfl

/-- `oK` is primitive recursive as a function of the tuple of its arguments. -/
theorem oK_primrec' : Primrec fun a => oK (f a) := (oddTableK_primrec.comp (oQ_primrec' hf)).of_eq fun _ => rfl

/-- `oP` is primitive recursive as a function of the tuple of its arguments. -/
theorem oP_primrec' : Primrec fun a => oP (f a) :=
  (Primrec.nat_max.comp (oK_primrec' hf) (oddTableP_primrec.comp (oQ_primrec' hf))).of_eq fun _ => rfl

/-- `oL` is primitive recursive as a function of the tuple of its arguments. -/
theorem oL_primrec' : Primrec fun a => oL (f a) := (oddRelLen_primrec' hf).of_eq fun _ => rfl

/-- `oA` is primitive recursive as a function of the tuple of its arguments. -/
theorem oA_primrec' : Primrec fun a => oA (f a) :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) (oQ_primrec' hf)) (Primrec.const 4)).of_eq
    fun _ => rfl

/-- `oDA` is primitive recursive as a function of the tuple of its arguments. -/
theorem oDA_primrec' : Primrec fun a => oDA (f a) :=
  (Primrec.nat_add.comp (oddWordLen_primrec' hf) (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.fst.comp (Primrec.snd.comp hf)))).of_eq fun _ => rfl

/-- `oU` is primitive recursive as a function of the tuple of its arguments. -/
theorem oU_primrec' : Primrec fun a => oU (f a) :=
  (oddTableU_primrec.comp (Primrec.pair (oQ_primrec' hf) (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp hf))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hf)))))).of_eq fun _ => rfl

/-- `oTabN` is primitive recursive as a function of the tuple of its arguments. -/
theorem oTabN_primrec' : Primrec fun a => oTabN (f a) :=
  (oddTableN_primrec.comp (oQ_primrec' hf) (Primrec.fst.comp (Primrec.snd.comp hf))).of_eq fun _ => rfl

/-- `oDl` is primitive recursive as a function of the tuple of its arguments. -/
theorem oDl_primrec' : Primrec fun a => oDl (f a) := by
  have hn := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (oQ_primrec' hf)) (oK_primrec' hf)
  have hp := Primrec.nat_mul.comp (oK_primrec' hf) (Primrec.nat_add.comp (primrec₂_natPow.comp (oP_primrec' hf)
    (Primrec.const 3)) (Primrec.const 1))
  exact (Primrec.nat_max.comp (pDl_primrec' hn hp (oK_primrec' hf)) (pRm_primrec' hn hp (oK_primrec' hf))).of_eq
    fun _ => rfl

/-- `oDm` is primitive recursive as a function of the tuple of its arguments. -/
theorem oDm_primrec' : Primrec fun a => oDm (f a) :=
  (Primrec.nat_max.comp (oDl_primrec' hf) (oddDmS_primrec' (oK_primrec' hf) (oL_primrec' hf) (oP_primrec' hf)
    (oK_primrec' hf))).of_eq fun _ => rfl

/-- `oNF` is primitive recursive as a function of the tuple of its arguments. -/
theorem oNF_primrec' : Primrec fun a => oNF (f a) :=
  (Primrec.nat_mul.comp (oK_primrec' hf) (primrec₂_natPow.comp (oK_primrec' hf) (Primrec.const 2))).of_eq
    fun _ => rfl

/-- `oFB` is primitive recursive as a function of the tuple of its arguments. -/
theorem oFB_primrec' : Primrec fun a => oFB (f a) :=
  (facBound_primrec' (oK_primrec' hf) (oL_primrec' hf)).of_eq fun _ => rfl

/-- `oW` is primitive recursive as a function of the tuple of its arguments. -/
theorem oW_primrec' : Primrec fun a => oW (f a) :=
  (Primrec.nat_max.comp (Primrec.const 4) (oddW_primrec' (oK_primrec' hf) (oL_primrec' hf) (oA_primrec' hf))).of_eq
    fun _ => rfl

/-- `oS` is primitive recursive as a function of the tuple of its arguments. -/
theorem oS_primrec' : Primrec fun a => oS (f a) :=
  (Primrec.nat_max.comp (inStrLen_primrec' (oK_primrec' hf) (oL_primrec' hf)) (Primrec.nat_max.comp
    (oNF_primrec' hf) (oFB_primrec' hf))).of_eq fun _ => rfl

/-! ### The slots and the codes -/

variable {gB gN : α → ℕ}

/-- The summand count `N + 3k² + k` of the cut table. -/
theorem oTabNN_primrec' (hN : Primrec gN) : Primrec fun a => gN a + 3 * oK (f a) ^ 2 + oK (f a) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp hN (Primrec.nat_mul.comp (Primrec.const 3)
    (primrec₂_natPow.comp (oK_primrec' hf) (Primrec.const 2)))) (oK_primrec' hf)

/-- The outer letters `2 + (4 nF + rulesB nF + 2 (N + 3k² + k)) + 2k` of the cut table. -/
theorem oTabNO_primrec' (hN : Primrec gN) :
    Primrec fun a => 2 + (4 * oNF (f a) + rulesB (oNF (f a)) + 2 * (gN a + 3 * oK (f a) ^ 2 + oK (f a))) +
      2 * oK (f a) := by
  have hF := oNF_primrec' hf
  have hR := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) hF) hF)
    (Primrec.nat_mul.comp (Primrec.const 3) hF)
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4) hF) hR) (Primrec.nat_mul.comp (Primrec.const 2) (oTabNN_primrec' hf hN))))
    (Primrec.nat_mul.comp (Primrec.const 2) (oK_primrec' hf))).of_eq fun _ => rfl

/-- `oWa` is primitive recursive as a function of the tuple of its arguments. -/
theorem oWa_primrec' : Primrec fun a => oWa (f a) (gN a) := by
  have hd := Primrec.nat_add.comp (oDA_primrec' hf) (Primrec.const 4)
  have hs := Primrec.nat_mul.comp hd (Primrec.nat_add.comp (oS_primrec' hf) (Primrec.const 2))
  exact (Primrec.nat_mul.comp (Primrec.nat_mul.comp hd (Primrec.nat_add.comp (Primrec.const 2) (redB_primrec' hs)))
    (primrec₂_natPow.comp (Primrec.nat_add.comp (oW_primrec' hf) (Primrec.const 2))
      (Primrec.nat_add.comp hs (Primrec.const 2)))).of_eq fun _ => rfl

/-- `oN0` is primitive recursive in its arguments. -/
theorem oN0_primrec' (hB : Primrec gB) (hN : Primrec gN) : Primrec fun a => oN0 (f a) (gB a) (gN a) := by
  have hT1 := Primrec.succ.comp (oTabN_primrec' hf)
  have hG := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (oddGensN_primrec'
    (Primrec.fst.comp hf) (Primrec.fst.comp (Primrec.snd.comp hf)))) (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.fst.comp (Primrec.snd.comp hf)))
  have hA := ansCardB_primrec' (oTabNN_primrec' hf hN) (oW_primrec' hf) (oS_primrec' hf) (oDA_primrec' hf)
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp hB (colPreB_primrec' (oK_primrec' hf) hT1 hG
    (Primrec.succ.comp (oddLeafN_primrec' hf)))) (decPartB_primrec' hT1 (oK_primrec' hf)
      (Primrec.nat_add.comp (oDA_primrec' hf) (Primrec.const 4)) hA (oWa_primrec' (gN := gN) hf) hB)).of_eq fun _ => rfl

/-- `oSlotX` is primitive recursive in its arguments. -/
theorem oSlotX_primrec' (hB : Primrec gB) : Primrec fun a => oSlotX (f a) (gB a) (gN a) := by
  have hQ := oQ_primrec' hf
  have hD1 := Primrec.succ.comp (oDm_primrec' hf)
  have hB1 := Primrec.succ.comp hB
  have h1 := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hB1 (Primrec.nat_mul.comp hQ hQ)) hQ)
    (primrec₂_natPow.comp hD1 (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (oU_primrec' hf)) (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp (Primrec.snd.comp hf))))
        (Primrec.const 3)))
  have h2 := Primrec.nat_add.comp (Primrec.nat_mul.comp hQ hQ) (Primrec.nat_mul.comp hD1 (Primrec.nat_mul.comp
    (primrec₂_natPow.comp hB1 (Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp (oWa_primrec' (gN := gN) hf)
      (Primrec.nat_add.comp hB (Primrec.const 2))))) (primrec₂_natPow.comp hD1 (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (oS_primrec' hf) (Primrec.nat_add.comp (oDA_primrec' hf) (Primrec.const 4)))
        (Primrec.const 2)))))
  have h3 := primrec₂_natPow.comp hD1 (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (oW_primrec' hf) (oS_primrec' hf)) (oFB_primrec' hf)) (Primrec.const 4))
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp h1 h2) h3).of_eq fun _ => rfl

/-- `oSlotLt` is primitive recursive in its arguments. -/
theorem oSlotLt_primrec' (hB : Primrec gB) : Primrec fun a => oSlotLt (f a) (gB a) :=
  (Primrec.nat_mul.comp (Primrec.nat_add.comp hB (oDm_primrec' hf)) (Primrec.const (numC01 + 3))).of_eq
    fun _ => rfl

/-- `oGl` is primitive recursive in its arguments. -/
theorem oGl_primrec' (hN : Primrec gN) :
    Primrec fun a => oGl (f a) (gN a) :=
  (offSB_primrec' (Primrec.nat_add.comp (Primrec.const 2) (primrec₂_natPow.comp
    (Primrec.const 2) (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (oQ_primrec' hf)))))
    (oTabNO_primrec' hf hN) (oDm_primrec' hf) (oNF_primrec' hf) (oFB_primrec' hf) (oTabNN_primrec' hf hN)
    (oW_primrec' hf) (oS_primrec' hf)).of_eq fun _ => rfl

/-- `oTL` is primitive recursive in its arguments. -/
theorem oTL_primrec' (hB : Primrec gB) (hN : Primrec gN) :
    Primrec fun a => oTL (f a) (gB a) (gN a) :=
  (Primrec.nat_mul.comp (Primrec.nat_add.comp (oN0_primrec' hf hB hN) (oGl_primrec' hf hN))
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (oSlotX_primrec' (gN := gN) hf hB)) (oSlotLt_primrec' hf hB)) (Primrec.const 2))).of_eq fun _ => rfl

/-- `oCD` is primitive recursive as a function of the tuple of its arguments. -/
theorem oCD_primrec' : Primrec fun a => oCD (f a) := by
  have hQ := oQ_primrec' hf
  have hl := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 2) (primrec₂_natPow.comp (Primrec.const 2)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hQ)))) (Primrec.const 2)
  have hG := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (oddGensN_primrec'
    (Primrec.fst.comp hf) (Primrec.fst.comp (Primrec.snd.comp hf)))) (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.fst.comp (Primrec.snd.comp hf)))
  exact (colDataB_primrec' hl (Primrec.succ.comp (oTabN_primrec' hf)) (oU_primrec' hf)
    (Primrec.succ.comp (oddLeafN_primrec' hf)) hG).of_eq fun _ => rfl

end Prim

/-! ### The grading part and the data of the extension -/

section Comp

variable {α : Type} [Primcodable α] {f : α → OddInts} {gB gN : α → ℕ}

/-- `oGP` is computable in its arguments. -/
theorem oGP_computable' (hf : Primrec f) (hB : Primrec gB) (hN : Primrec gN) :
    Computable fun a => oGP (f a) (gB a) (gN a) := by
  have ht := Primrec.pair (Primrec.nat_add.comp (Primrec.const 2) (primrec₂_natPow.comp (Primrec.const 2)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (oQ_primrec' hf))))) (Primrec.pair
      (oTabNO_primrec' hf hN) (Primrec.pair (oDm_primrec' hf) (Primrec.pair (oNF_primrec' hf) (Primrec.pair
        (oFB_primrec' hf) (Primrec.pair (oTabNN_primrec' hf hN) (Primrec.pair (oW_primrec' hf) (oS_primrec' hf)))))))
  exact (gpB_computable.comp (Computable.pair ht.to_comp (oN0_primrec' hf hB hN).to_comp)).of_eq fun _ => rfl

/-- `oExtN` is computable in its arguments. -/
theorem oExtN_computable' (hf : Primrec f) (hB : Primrec gB) (hN : Primrec gN) :
    Computable fun a => oExtN (f a) (gB a) (gN a) :=
  (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp (oTL_primrec' hf hB hN).to_comp (oGP_computable' hf hB hN))
    (oCD_primrec' hf).to_comp) (oddCycN_primrec' (Primrec.fst.comp hf)
      (Primrec.fst.comp (Primrec.snd.comp hf))).to_comp) (oN0_primrec' hf hB hN).to_comp).of_eq fun _ => rfl

/-- **The size of the grading part is computable** in `(x, B, N)`. -/
theorem oGP_computable : Computable fun p : OddInts × ℕ × ℕ => oGP p.1 p.2.1 p.2.2 :=
  oGP_computable' Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

/-- **The size of the data of the extension is computable** in `(x, B, N)`. -/
theorem oExtN_computable : Computable fun p : OddInts × ℕ × ℕ => oExtN p.1 p.2.1 p.2.2 :=
  oExtN_computable' Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

end Comp

end SymPlGH.Decision.Compile.Bal.OddCol
