//! The three parameter sets (FIPS 204, Tables 1 and 2).

/// The most rows and columns that a matrix has in any set.
pub const MAX_K: usize = 8;
/// See [MAX_K].
pub const MAX_L: usize = 7;

/// A parameter set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Set {
    /// ML-DSA-44.
    MlDsa44,
    /// ML-DSA-65.
    MlDsa65,
    /// ML-DSA-87.
    MlDsa87,
}

/// The numbers of one set.
#[derive(Clone, Copy, Debug)]
pub struct Params {
    /// Rows of the matrix.
    pub k: usize,
    /// Columns of the matrix.
    pub l: usize,
    /// Bound on the coefficients of s1 and s2.
    pub eta: u32,
    /// Nonzero coefficients of a challenge.
    pub tau: usize,
    /// tau times eta.
    pub beta: u32,
    /// Bound on the coefficients of the nonce.
    pub gamma1: u32,
    /// Half the width of a rounding cell.
    pub gamma2: u32,
    /// The most ones in a hint.
    pub omega: usize,
    /// Bytes of the commitment hash (lambda / 4).
    pub hash: usize,
    /// Bits of a packed coefficient of s1 and s2.
    pub eta_bits: u32,
    /// Bits of a packed coefficient of z.
    pub z_bits: u32,
    /// Bits of a packed coefficient of w1.
    pub w_bits: u32,
    /// The number of rounding cells, (q - 1) / (2 gamma2).
    pub cells: u32,
    /// 2^44 / (2 gamma2), rounded up. It turns the division by 2 gamma2 into a product.
    pub cell_inverse: u64,
}

impl Set {
    /// The numbers of this set.
    pub const fn params(self) -> Params {
        match self {
            Set::MlDsa44 => Params {
                k: 4,
                l: 4,
                eta: 2,
                tau: 39,
                beta: 78,
                gamma1: 131072,
                gamma2: 95232,
                omega: 80,
                hash: 32,
                eta_bits: 3,
                z_bits: 18,
                w_bits: 6,
                cells: 44,
                cell_inverse: 92364889,
            },
            Set::MlDsa65 => Params {
                k: 6,
                l: 5,
                eta: 4,
                tau: 49,
                beta: 196,
                gamma1: 524288,
                gamma2: 261888,
                omega: 55,
                hash: 48,
                eta_bits: 4,
                z_bits: 20,
                w_bits: 4,
                cells: 16,
                cell_inverse: 33587233,
            },
            Set::MlDsa87 => Params {
                k: 8,
                l: 7,
                eta: 2,
                tau: 60,
                beta: 120,
                gamma1: 524288,
                gamma2: 261888,
                omega: 75,
                hash: 64,
                eta_bits: 3,
                z_bits: 20,
                w_bits: 4,
                cells: 16,
                cell_inverse: 33587233,
            },
        }
    }

    /// Bytes of a public key.
    pub const fn pk_len(self) -> usize {
        32 + 320 * self.params().k
    }

    /// Bytes of a secret key.
    pub const fn sk_len(self) -> usize {
        let p = self.params();
        128 + 32 * p.eta_bits as usize * (p.l + p.k) + 416 * p.k
    }

    /// Bytes of a signature.
    pub const fn sig_len(self) -> usize {
        let p = self.params();
        p.hash + 32 * p.z_bits as usize * p.l + p.omega + p.k
    }

    /// Bytes of an encoded w1.
    pub const fn w1_len(self) -> usize {
        let p = self.params();
        32 * p.w_bits as usize * p.k
    }
}
