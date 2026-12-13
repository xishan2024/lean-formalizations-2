module

public import Std.Tactic

@[expose] public section

namespace QutritPR

/-- A fixed-width word, stored least-significant bit first. -/
def Word : Nat → Type
  | 0 => Unit
  | k+1 => Bool × Word k

/-- The integer represented by a bit. -/
def bit (b : Bool) : Nat := if b then 1 else 0

/-- The integer represented by a fixed-width word. -/
def encode : {k : Nat} → Word k → Nat
  | 0, _ => 0
  | _+1, (u, rest) => bit u + 2 * encode rest

theorem encode_lt : {k : Nat} → (w : Word k) → encode w < 2^k
  | 0, _ => by simp [encode]
  | k+1, (u, rest) => by
    have h := encode_lt rest
    cases u <;> simp [encode, bit, Nat.pow_succ] <;> omega

/-- Successive parity bits of a natural number, truncated to the specified width. -/
def decodeNat : (k : Nat) → Nat → Word k
  | 0, _ => ()
  | k+1, n => (n % 2 == 1, decodeNat k (n / 2))

/-- The fixed-width word corresponding to an integer smaller than its range. -/
def decode {k : Nat} (x : Fin (2^k)) : Word k := decodeNat k x.val

theorem encode_decodeNat : (k n : Nat) → n < 2^k → encode (decodeNat k n) = n
  | 0, n, h => by simp at h; simp [encode, h]
  | k+1, n, h => by
    have h' : n / 2 < 2^k := by rw [Nat.pow_succ] at h; omega
    have hb : bit (n % 2 == 1) = n % 2 := by
      by_cases ht : n % 2 = 1
      · simp [bit, ht]
      · have hz : n % 2 = 0 := by omega
        simp [bit, hz]
    simp only [decodeNat, encode, hb, encode_decodeNat k (n / 2) h']
    omega

theorem encode_injective : {k : Nat} → (a b : Word k) → encode a = encode b → a = b
  | 0, (), (), _ => rfl
  | k+1, (u, a), (v, b), h => by
    change bit u + 2 * encode a = bit v + 2 * encode b at h
    have hbit : bit u = bit v := by
      have hu : bit u < 2 := by cases u <;> decide
      have hv : bit v < 2 := by cases v <;> decide
      omega
    have huv : u = v := by cases u <;> cases v <;> simp_all [bit]
    have hab : encode a = encode b := by omega
    have e := encode_injective a b hab
    rw [huv, e]

theorem encode_decode {k : Nat} (x : Fin (2^k)) : encode (decode x) = x.val :=
  encode_decodeNat k x.val x.isLt

theorem decode_encode {k : Nat} (x : Word k) : decode ⟨encode x, encode_lt x⟩ = x :=
  encode_injective _ _ (encode_decode _)

/-- Bob's PR outputs when Alice starts with input `x` and continues to
query with that input only while all the preceding outputs are one.
Bob queries each box with the same bit `y`. -/
def prCarry : {k : Nat} → Bool → Bool → Word k → Word k
  | 0, _, _, _ => ()
  | _+1, x, y, (u, rest) => (Bool.xor u (x && y), prCarry (x && u) y rest)

/-- The bit remaining after the final query is the outgoing carry. -/
def carryOut : {k : Nat} → Bool → Bool → Word k → Bool
  | 0, x, y, _ => x && y
  | _+1, x, y, (u, rest) => carryOut (x && u) y rest

/-- Exact integer arithmetic for all word lengths, including the empty word. -/
theorem encode_prCarry_full : {k : Nat} → (x y : Bool) → (w : Word k) →
    encode (prCarry x y w) + 2^k * bit (carryOut x y w) = encode w + bit (x && y)
  | 0, x, y, () => by simp [encode, carryOut]
  | k+1, x, y, (u, rest) => by
    have h := encode_prCarry_full (x && u) y rest
    have b : bit (Bool.xor u (x && y)) + 2 * bit ((x && u) && y) =
        bit u + bit (x && y) := by cases x <;> cases y <;> cases u <;> decide
    change bit (Bool.xor u (x && y)) + 2 * encode (prCarry (x && u) y rest) +
      2^(k+1) * bit (carryOut (x && u) y rest) = bit u + 2 * encode rest + bit (x && y)
    rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc]
    omega

/-- The `k` ordinary binary PR boxes implement addition modulo `2^k`. -/
theorem encode_prCarry {k : Nat} (x y : Bool) (w : Word k) :
    encode (prCarry x y w) = (encode w + bit (x && y)) % 2^k := by
  rw [← encode_prCarry_full x y w, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (encode_lt _)]


/-- The bit of a fixed-width word at its zero-based query index. -/
def getBit : {k : Nat} → Word k → Fin k → Bool
  | 0, _, i => Fin.elim0 i
  | _+1, (u, rest), i => Fin.cases u (getBit rest) i

/-- The word assembled from the outputs in their query order. -/
def ofBits : (k : Nat) → (Fin k → Bool) → Word k
  | 0, _ => ()
  | k+1, f => (f 0, ofBits k (fun i => f i.succ))

@[simp] theorem getBit_ofBits : (k : Nat) → (f : Fin k → Bool) → (i : Fin k) →
    getBit (ofBits k f) i = f i
  | 0, _, i => Fin.elim0 i
  | k+1, f, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact getBit_ofBits k (fun j => f j.succ) j

theorem word_ext : {k : Nat} → (w z : Word k) →
    (∀ i, getBit w i = getBit z i) → w = z
  | 0, (), (), _ => rfl
  | _+1, (u, w), (v, z), h => by
    have h₀ : u = v := h 0
    have h₁ : w = z := word_ext w z (fun i => h i.succ)
    rw [h₀, h₁]

theorem ofBits_getBit {k : Nat} (w : Word k) : ofBits k (getBit w) = w :=
  word_ext _ _ (getBit_ofBits k (getBit w))

/-- Whether all Alice's outputs before the queried index are one. -/
def prefixOnes : {k : Nat} → Word k → Fin k → Bool
  | 0, _, i => Fin.elim0 i
  | _+1, (u, rest), i => Fin.cases true (fun j => u && prefixOnes rest j) i

theorem prefixOnes_iff : {k : Nat} → (w : Word k) → (i : Fin k) →
    prefixOnes w i = true ↔ ∀ j : Fin k, j < i → getBit w j = true
  | 0, _, i => Fin.elim0 i
  | k+1, (u, w), i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [prefixOnes]
    · change (u && prefixOnes w j) = true ↔
        ∀ h, h < j.succ → getBit (k := k+1) (u, w) h = true
      rw [Bool.and_eq_true, prefixOnes_iff w j]
      constructor
      · rintro ⟨hu, hw⟩ h
        refine Fin.cases ?_ (fun z => ?_) h
        · exact fun _ => hu
        · exact fun hz => hw z (Fin.succ_lt_succ_iff.mp hz)
      · intro h
        exact ⟨h 0 (by change 0 < j.val + 1; omega),
          fun z hz => h z.succ (Fin.succ_lt_succ_iff.mpr hz)⟩

/-- Alice's input for each binary PR box, depending only on already seen bits. -/
def aliceInput {k : Nat} (x : Bool) (w : Word k) (i : Fin k) : Bool :=
  x && prefixOnes w i

/-- At each query the actual outputs obey the PR parity law. -/
theorem getBit_prCarry : {k : Nat} → (x y : Bool) → (w : Word k) → (i : Fin k) →
    getBit (prCarry x y w) i = Bool.xor (getBit w i) (aliceInput x w i && y)
  | 0, _, _, _, i => Fin.elim0 i
  | _+1, x, y, (u, w), i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [prCarry, getBit, aliceInput, prefixOnes]
    · change getBit (prCarry (x && u) y w) j =
        Bool.xor (getBit w j) ((x && (u && prefixOnes w j)) && y)
      rw [getBit_prCarry]
      simp [aliceInput, Bool.and_assoc]

/-- Any Bob transcript satisfying all of the protocol's PR equations is the carry word. -/
theorem eq_prCarry_of_parity {k : Nat} (x y : Bool) (u v : Word k)
    (h : ∀ i, getBit v i = Bool.xor (getBit u i) (aliceInput x u i && y)) :
    v = prCarry x y u := by
  exact word_ext _ _ (fun i => (h i).trans (getBit_prCarry x y u i).symm)

end QutritPR

end
