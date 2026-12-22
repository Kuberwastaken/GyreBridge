//! The first byte of each message, and the purposes of tags and signatures.

/// From the coordinator: the listed parties with their hellos.
pub const START: u8 = 1;
/// The dealers with their headers, the receiver's parcels and a request for parts.
pub const TEST: u8 = 2;
/// The sums of a round and the next request for parts.
pub const SUMS: u8 = 3;
/// Another request for parts of the same round.
pub const AGAIN: u8 = 4;
/// Echoes of other members.
pub const ECHOED: u8 = 5;
/// A robust opening.
pub const OPENED: u8 = 6;
/// A message to sign.
pub const SIGN: u8 = 7;
/// A call for votes on disclosure.
pub const VOTE: u8 = 8;
/// Votes of other members.
pub const VOTED: u8 = 9;
/// A message to sign, with the signed approvals of T parties.
pub const SIGN_APPROVED: u8 = 10;
/// Objections to answer.
pub const OBJECTED: u8 = 11;
/// The answers for the receiver, and a request for parts.
pub const ANSWERED: u8 = 12;
/// A request, with no number, to sign a statement that the member has tagged.
pub const ATTEST: u8 = 13;
/// The marks under which a view takes in a challenge, and the end of a signature.
pub const CHALLENGE: u8 = 14;
/// See [CHALLENGE].
pub const SIGNED: u8 = 15;

/// From a party: a dealing.
pub const DEAL: u8 = 1;
/// Parts of sums.
pub const PARTS: u8 = 2;
/// A complaint, with no body.
pub const COMPLAINT: u8 = 3;
/// Tags of an echo or a vote.
pub const TAGS: u8 = 4;
/// Shares with their tags.
pub const SHARES: u8 = 5;
/// The disclosed seed.
pub const SEED: u8 = 6;
/// The end of a step, with no body, or with a certificate after key generation. A host also sends it, with no body,
/// for a batch that ended when its share was erased.
pub const DONE: u8 = 7;
/// The shares of a mask, with no tags.
pub const MASK: u8 = 10;
/// Objections to links.
pub const OBJECT: u8 = 11;
/// Answers to objections.
pub const ANSWER: u8 = 12;
/// The count of messages taken, from a member that lacks valid tags or declines a message.
pub const LACK: u8 = 13;
/// A signature in place of tags.
pub const ATTESTED: u8 = 14;
/// Shares for newcomers.
pub const GIVE: u8 = 8;
/// The count of messages taken so far, in answer to an empty delivery.
pub const SEEN: u8 = 9;

/// What a tag speaks of: the view before the ends open.
pub const ON_VIEW: u8 = 1;
/// The ends of the check.
pub const ON_ENDS: u8 = 2;
/// A use of the batch.
pub const ON_USE: u8 = 3;
/// The first opening of a use: digits, or rho.
pub const ON_FIRST: u8 = 4;
/// The second opening: responses, or t.
pub const ON_SECOND: u8 = 5;
/// The third opening of the wide form: the masks on the band.
pub const ON_THIRD: u8 = 6;
/// A vote for disclosure.
pub const ON_VOTE: u8 = 7;

/// The kinds of digest, each a function of its own. Of the purpose of a record.
pub const OF_PURPOSE: u8 = 1;
/// Of a record.
pub const OF_RECORD: u8 = 2;
/// Of what a link signature covers.
pub const OF_LINK: u8 = 3;
/// Of rho and t.
pub const OF_KEY: u8 = 4;
/// Of the name of a sharing.
pub const OF_SHARING: u8 = 5;
/// Of what a certificate covers.
pub const OF_CERTIFICATE: u8 = 6;
/// Of a task.
pub const OF_TASK: u8 = 7;
/// Of t and the expanded matrix.
pub const OF_MATRIX: u8 = 8;
/// Of a link key.
pub const OF_LINK_KEY: u8 = 9;
/// Of an identity key.
pub const OF_IDENTITY: u8 = 10;
/// Of what an objection covers.
pub const OF_OBJECTION: u8 = 11;
/// Of what a hello covers.
pub const OF_HELLO: u8 = 12;
/// Of the name of a batch.
pub const OF_BATCH: u8 = 13;
/// Of what a header's signature covers.
pub const OF_HEADER: u8 = 14;
/// Of the digests of a dealing.
pub const OF_DEALING: u8 = 15;
/// Of a member's parcel.
pub const OF_PARCEL: u8 = 16;
/// Of a statement under tags.
pub const OF_STATEMENT: u8 = 17;
/// Of a view with a group.
pub const OF_GROUP: u8 = 18;
/// Of a vector of shares.
pub const OF_BODY: u8 = 19;
/// Of a request to sign.
pub const OF_REQUEST: u8 = 20;
/// Of what an approval covers.
pub const OF_APPROVAL: u8 = 21;
/// Of what a giver signs.
pub const OF_GIVEN: u8 = 22;
/// Of a newcomer's parcel.
pub const OF_GIFT: u8 = 23;
/// Of a reply, as the coordinator notes it.
pub const OF_REPLY: u8 = 24;
/// Of what a receipt covers.
pub const OF_RECEIPT: u8 = 25;
/// Of the fields of a stored share. They hold secrets, and the digest stays beside them.
pub const OF_STORED: u8 = 26;

/// Context strings of identity signatures.
pub const HELLO: &[u8] = b"gyre/hello";
/// See [HELLO].
pub const LINK: &[u8] = b"gyre/link";
/// See [HELLO].
pub const OBJECTION: &[u8] = b"gyre/objection";
/// See [HELLO].
pub const HEADER: &[u8] = b"gyre/header";
/// See [HELLO].
pub const GIVEN: &[u8] = b"gyre/given";
/// See [HELLO].
pub const APPROVAL: &[u8] = b"gyre/approval";
/// See [HELLO].
pub const CERTIFICATE: &[u8] = b"gyre/certificate";
/// See [HELLO].
pub const STATEMENT: &[u8] = b"gyre/statement";
/// See [HELLO].
pub const STORED: &[u8] = b"gyre/stored";

/// Why a party refuses a message, which leaves its state unchanged, but for the count of calls.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Abort {
    /// Lengths, ranges, digests or signatures fail.
    Malformed,
    /// The message has no place at this stage.
    OutOfTurn,
    /// Too few valid tags or shares. A member replies with [LACK] in place of this error.
    TooFew,
    /// The caller has not approved the message (a member replies [LACK]), or a task or seed does not fit.
    NotApproved,
}
